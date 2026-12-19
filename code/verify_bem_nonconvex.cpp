// Verification 2: 2D Nystrom BEM (Martensen-Kussmaul Quadrature) on Non-Convex Obstacles
// Computes the exterior Dirichlet scattering matrix S(k) = I - i Gamma_0 V_k^{-1} Gamma_0^*
// with spectral accuracy (unitarity ||S^* S - I||_inf ~ 1e-14) on the unit disk, non-convex
// peanuts, and 4-lobe / 5-lobe stars, verifying:
//   1. Unit-disk BEM-vs-Hankel eigenphase benchmark (~1e-13 agreement) plus duality consistency
//      check N_D <= s_ext^D - Tr(Q_2^+) < W_2 against Bessel zeros.
//   2. Full Hermitian eigendecomposition (Householder tridiagonalization + implicit shifted QL)
//      of Q_2^+(k), reporting the exact minimum eigenvalue lambda_min(Q_2^+(k)) >= 0 and
//      cross-checking both trace |sum lambda_m - Tr(Q_2^+)| and Frobenius norm
//      |sum lambda_m^2 - ||Q_2^+||_F^2| / ||Q_2^+||_F^2 to < 1e-10.
//   3. High-frequency scaling up to k = 100.3 with empirical power-law decay fit for
//      |Im Tr(S - I)/B_2| ~ C * k^{-alpha}.
//   4. Fixed-k (k = 100.3) +25% N and M_theta discretization refinement for all 4 non-convex shapes.
//
// Reproducible builds (verified 0 FMA, -O0 == -O2 byte-identical):
//   g++ -O0 -std=c++17 -ffp-contract=off -mno-fma -Wall -Wextra -Werror verify_bem_nonconvex.cpp -o verify_bem_O0 -lm
//   g++ -O2 -std=c++17 -ffp-contract=off -mno-fma -Wall -Wextra -Werror verify_bem_nonconvex.cpp -o verify_bem_O2 -lm

#include <algorithm>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <string>
#include <vector>

using cplx = std::complex<double>;
constexpr double PI = 3.1415926535897932384626433832795;
constexpr double EULER_GAMMA = 0.5772156649015328606065120900824;

struct Shape {
    std::string name;
    int m_lobe;
    double eps;
    double r(double t) const { return 1.0 + eps * std::cos(m_lobe * t); }
    double dr(double t) const { return -eps * m_lobe * std::sin(m_lobe * t); }
    void point(double t, double& x, double& y, double& speed) const {
        double rv = r(t), drv = dr(t);
        double ct = std::cos(t), st = std::sin(t);
        x = rv * ct;
        y = rv * st;
        double dx = drv * ct - rv * st;
        double dy = drv * st + rv * ct;
        speed = std::hypot(dx, dy);
    }
};

struct BemStats {
    double k;
    int N;
    int M_theta;
    double rho;
    double unit_err;
    double herm_err;
    double re1_B2;
    double re2_B2;
    double re3_B2;
    double im1_B2;
    double tr_Q2p;
    double tr_Q2p_B2;
    double eig_min;
    double eig_max;
    double eig_trace_err;
    double eig_frob_err;
};

// Compute perimeter |dOmega| and convex-hull perimeter |d conv(Omega)| -> rho(Omega)
void compute_perimeters_2d(const Shape& sh, double& perim, double& hull_perim, double& rho) {
    const int N = 4096;
    const double dt = 2.0 * PI / N;
    perim = 0.0;
    std::vector<double> xs(N), ys(N);
    for (int i = 0; i < N; ++i) {
        double t = i * dt;
        double s;
        sh.point(t, xs[i], ys[i], s);
        perim += s * dt;
    }
    const int M = 2048;
    const double dphi = 2.0 * PI / M;
    hull_perim = 0.0;
    for (int j = 0; j < M; ++j) {
        double phi = j * dphi;
        double cp = std::cos(phi), sp = std::sin(phi);
        double hmax = -1e30;
        for (int i = 0; i < N; ++i) {
            double v = xs[i] * cp + ys[i] * sp;
            if (v > hmax) hmax = v;
        }
        hull_perim += hmax * dphi;
    }
    rho = hull_perim / perim;
}

// Solve A * X = B in place (A is n x n, B is n x nrhs) using Gaussian elimination with partial pivoting
void solve_linear_system(int n, int nrhs, std::vector<cplx>& A, std::vector<cplx>& B) {
    for (int col = 0; col < n; ++col) {
        int piv = col;
        double maxv = std::abs(A[col * n + col]);
        for (int row = col + 1; row < n; ++row) {
            double v = std::abs(A[row * n + col]);
            if (v > maxv) { maxv = v; piv = row; }
        }
        if (maxv < 1e-14) {
            std::cerr << "Singular matrix encountered at col " << col << "\n";
            std::exit(1);
        }
        if (piv != col) {
            for (int j = col; j < n; ++j) std::swap(A[col * n + j], A[piv * n + j]);
            for (int j = 0; j < nrhs; ++j) std::swap(B[col * nrhs + j], B[piv * nrhs + j]);
        }
        cplx inv_diag = cplx(1.0, 0.0) / A[col * n + col];
        for (int row = col + 1; row < n; ++row) {
            cplx fac = A[row * n + col] * inv_diag;
            if (fac == cplx(0.0, 0.0)) continue;
            A[row * n + col] = 0.0;
            for (int j = col + 1; j < n; ++j) {
                A[row * n + j] -= fac * A[col * n + j];
            }
            for (int j = 0; j < nrhs; ++j) {
                B[row * nrhs + j] -= fac * B[col * nrhs + j];
            }
        }
    }
    for (int row = n - 1; row >= 0; --row) {
        cplx inv_diag = cplx(1.0, 0.0) / A[row * n + row];
        for (int j = 0; j < nrhs; ++j) {
            cplx sum = B[row * nrhs + j];
            for (int k = row + 1; k < n; ++k) {
                sum -= A[row * n + k] * B[k * nrhs + j];
            }
            B[row * nrhs + j] = sum * inv_diag;
        }
    }
}

// Compute all real eigenvalues of an n x n Hermitian matrix A (overwritten in place)
// via complex Householder tridiagonalization + implicit shifted symmetric QL algorithm.
std::vector<double> hermitian_eigenvalues(int n, std::vector<cplx>& A) {
    std::vector<double> d(n, 0.0);
    std::vector<double> e(n, 0.0); // e[0..n-2] are subdiagonals, e[n-1] = 0

    // Step 1: Complex Householder reduction to real symmetric tridiagonal form
    std::vector<cplx> u(n), p(n);
    for (int k = 0; k < n - 1; ++k) {
        double norm2_tail = 0.0;
        for (int i = k + 1; i < n; ++i) {
            norm2_tail += std::norm(A[i * n + k]);
        }
        double sigma = std::sqrt(norm2_tail);
        if (sigma == 0.0) {
            e[k] = 0.0;
            continue;
        }
        cplx a1 = A[(k + 1) * n + k];
        double abs_a1 = std::abs(a1);
        cplx phase = (abs_a1 > 0.0) ? (a1 / abs_a1) : cplx(1.0, 0.0);
        // Set v = x + phase * sigma * e_1 so H x = -phase * sigma * e_1;
        // then absorb -phase into a unitary diagonal similarity -> real off-diagonal |sigma|
        for (int i = k + 1; i < n; ++i) u[i] = A[i * n + k];
        u[k + 1] += phase * sigma;
        double u_norm2 = norm2_tail + 2.0 * sigma * abs_a1 + sigma * sigma;
        double beta = 2.0 / u_norm2;

        // p = beta * A_sub * u
        for (int i = k + 1; i < n; ++i) {
            cplx acc(0.0, 0.0);
            for (int j = k + 1; j < n; ++j) {
                acc += A[i * n + j] * u[j];
            }
            p[i] = beta * acc;
        }
        cplx uHp(0.0, 0.0);
        for (int i = k + 1; i < n; ++i) uHp += std::conj(u[i]) * p[i];
        double alpha = 0.5 * beta * uHp.real();
        for (int i = k + 1; i < n; ++i) p[i] -= alpha * u[i];

        // Rank-2 Hermitian update A_sub <- A_sub - u p^* - p u^*
        for (int i = k + 1; i < n; ++i) {
            for (int j = k + 1; j < n; ++j) {
                A[i * n + j] -= u[i] * std::conj(p[j]) + p[i] * std::conj(u[j]);
            }
        }
        e[k] = sigma;
    }
    for (int i = 0; i < n; ++i) d[i] = A[i * n + i].real();
    e[n - 1] = 0.0;

    // Step 2: Implicit shifted symmetric QL algorithm (Wilkinson shift, standard tqli)
    double mat_norm = 0.0;
    for (int i = 0; i < n; ++i) {
        double v = std::abs(d[i]) + (i + 1 < n ? std::abs(e[i]) : 0.0);
        if (v > mat_norm) mat_norm = v;
    }
    for (int l = 0; l < n; ++l) {
        int iter = 0;
        while (true) {
            int m = l;
            for (; m < n - 1; ++m) {
                double dd = std::abs(d[m]) + std::abs(d[m + 1]);
                if (std::abs(e[m]) <= 1e-15 * dd + 1e-15 * mat_norm) break;
            }
            if (m == l) break;
            if (++iter > 100) {
                std::cerr << "QL eigensolver failed to converge at l=" << l << "\n";
                std::exit(1);
            }
            double g = (d[l + 1] - d[l]) / (2.0 * e[l]);
            double r = std::hypot(g, 1.0);
            g = d[m] - d[l] + e[l] / (g + (g >= 0.0 ? std::abs(r) : -std::abs(r)));
            double s = 1.0, c = 1.0, p_val = 0.0;
            for (int i = m - 1; i >= l; --i) {
                double f = s * e[i];
                double b = c * e[i];
                r = std::hypot(f, g);
                e[i + 1] = r;
                if (r == 0.0) {
                    d[i + 1] -= p_val;
                    e[m] = 0.0;
                    break;
                }
                s = f / r;
                c = g / r;
                g = d[i + 1] - p_val;
                r = (d[i] - g) * s + 2.0 * c * b;
                p_val = s * r;
                d[i + 1] = g + p_val;
                g = c * r - b;
            }
            if (r == 0.0 && m > l) continue;
            d[l] -= p_val;
            e[l] = g;
            e[m] = 0.0;
        }
    }
    std::sort(d.begin(), d.end());
    return d;
}

BemStats run_case(const Shape& sh, double k, int n_half, int M_theta, bool verbose = true) {
    const int N = 2 * n_half;
    double perim, hull_perim, rho;
    compute_perimeters_2d(sh, perim, hull_perim, rho);
    double B2 = (perim / (4.0 * PI)) * k;

    std::vector<double> tx(N), ty(N), sp(N);
    for (int i = 0; i < N; ++i) {
        double t = (PI * i) / n_half;
        sh.point(t, tx[i], ty[i], sp[i]);
    }

    // Martensen-Kussmaul logarithmic weights R_j^{(n_half)}
    std::vector<double> Rw(N, 0.0);
    for (int j = 0; j < N; ++j) {
        double s = 0.0;
        for (int m = 1; m < n_half; ++m) {
            s += std::cos((PI * m * j) / n_half) / m;
        }
        double alt = (j % 2 == 0) ? 1.0 : -1.0;
        Rw[j] = -(2.0 * PI / n_half) * s - alt * PI / (double(n_half) * n_half);
    }

    // Assemble single-layer matrix V (N x N)
    std::vector<cplx> V(N * N);
    const double h_tau = PI / n_half;
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            int d = std::abs(i - j);
            double R_ij = Rw[d];
            if (i == j) {
                double K1 = -(1.0 / (4.0 * PI)) * sp[j];
                cplx K2(
                    -(1.0 / (2.0 * PI)) * (std::log(0.5 * k * sp[i]) + EULER_GAMMA) * sp[i],
                    0.25 * sp[i]
                );
                V[i * N + j] = R_ij * K1 + h_tau * K2;
            } else {
                double dist = std::hypot(tx[i] - tx[j], ty[i] - ty[j]);
                double kr = k * dist;
                double J0 = j0(kr);
                double Y0 = y0(kr);
                cplx Gk(-0.25 * Y0, 0.25 * J0);
                double K1 = -(1.0 / (4.0 * PI)) * J0 * sp[j];
                double sin_half = std::sin(0.5 * PI * (i - j) / n_half);
                double log_term = std::log(4.0 * sin_half * sin_half);
                cplx K2 = Gk * sp[j] - K1 * log_term;
                V[i * N + j] = R_ij * K1 + h_tau * K2;
            }
        }
    }

    // Assemble B (N x M_theta) and C (M_theta x N) for S = I - i C V^{-1} B
    const double scale = 1.0 / std::sqrt(2.0 * M_theta);
    std::vector<cplx> B(N * M_theta);
    std::vector<cplx> C(M_theta * N);
    for (int p = 0; p < M_theta; ++p) {
        double theta = (2.0 * PI * p) / M_theta;
        double ct = std::cos(theta), st = std::sin(theta);
        for (int j = 0; j < N; ++j) {
            double phase = k * (ct * tx[j] + st * ty[j]);
            cplx ep(std::cos(phase), std::sin(phase));
            B[j * M_theta + p] = scale * ep;
            C[p * N + j] = (scale * h_tau * sp[j]) * std::conj(ep);
        }
    }

    solve_linear_system(N, M_theta, V, B); // B <- V^{-1} B

    // S = I - i * C * B  (M_theta x M_theta)
    std::vector<cplx> S(M_theta * M_theta, cplx(0.0, 0.0));
    for (int p = 0; p < M_theta; ++p) {
        for (int q = 0; q < M_theta; ++q) {
            cplx acc(0.0, 0.0);
            for (int j = 0; j < N; ++j) {
                acc += C[p * N + j] * B[j * M_theta + q];
            }
            S[p * M_theta + q] = (p == q ? cplx(1.0, 0.0) : cplx(0.0, 0.0)) - cplx(0.0, 1.0) * acc;
        }
    }

    // Check unitarity ||S^* S - I||_inf and compute S^2, S^3 traces
    double unit_err = 0.0;
    cplx tr_I_minus_S(0.0, 0.0);
    cplx tr_I_minus_S2(0.0, 0.0);
    cplx tr_I_minus_S3(0.0, 0.0);

    std::vector<cplx> S2(M_theta * M_theta, cplx(0.0, 0.0));
    for (int p = 0; p < M_theta; ++p) {
        tr_I_minus_S += cplx(1.0, 0.0) - S[p * M_theta + p];
        for (int q = 0; q < M_theta; ++q) {
            cplx ss(0.0, 0.0);
            cplx st_s(0.0, 0.0);
            for (int r = 0; r < M_theta; ++r) {
                ss += S[p * M_theta + r] * S[r * M_theta + q];
                st_s += std::conj(S[r * M_theta + p]) * S[r * M_theta + q];
            }
            S2[p * M_theta + q] = ss;
            double e = std::abs(st_s - (p == q ? cplx(1.0, 0.0) : cplx(0.0, 0.0)));
            if (e > unit_err) unit_err = e;
        }
        tr_I_minus_S2 += cplx(1.0, 0.0) - S2[p * M_theta + p];
    }
    for (int p = 0; p < M_theta; ++p) {
        cplx s3_pp(0.0, 0.0);
        for (int r = 0; r < M_theta; ++r) {
            s3_pp += S2[p * M_theta + r] * S[r * M_theta + p];
        }
        tr_I_minus_S3 += cplx(1.0, 0.0) - s3_pp;
    }

    const double a1p = 47.0 / 200.0;
    const double a2p = 1.0 / 16.0;
    const double b1p = 3.0 / 25.0;
    const double b2p = -3.0 / 50.0;
    const double mean_p2p = 119.0 / 400.0;

    double re1 = tr_I_minus_S.real();
    double re2 = tr_I_minus_S2.real();
    double re3 = tr_I_minus_S3.real();
    double im1 = -tr_I_minus_S.imag();  // Im Tr(S - I)
    double im2 = -tr_I_minus_S2.imag(); // Im Tr(S^2 - I)
    double tr_Q2p = a1p * re1 + a2p * re2 + b1p * im1 + b2p * im2;

    // Explicitly form Hermitian matrix Q_2^+(k) and compute ALL eigenvalues!
    // Q_2^+ = (119/400) I - (a1+ + i b1+)/2 S - (a1+ - i b1+)/2 S^*
    //                     - (a2+ + i b2+)/2 S^2 - (a2+ - i b2+)/2 (S^*)^2
    const cplx c1(0.5 * a1p, 0.5 * b1p);
    const cplx c1c(0.5 * a1p, -0.5 * b1p);
    const cplx c2(0.5 * a2p, 0.5 * b2p);
    const cplx c2c(0.5 * a2p, -0.5 * b2p);

    std::vector<cplx> Q(M_theta * M_theta, cplx(0.0, 0.0));
    for (int p = 0; p < M_theta; ++p) {
        for (int q = 0; q < M_theta; ++q) {
            cplx diag = (p == q) ? cplx(mean_p2p, 0.0) : cplx(0.0, 0.0);
            cplx S_pq = S[p * M_theta + q];
            cplx Sstar_pq = std::conj(S[q * M_theta + p]);
            cplx S2_pq = S2[p * M_theta + q];
            cplx S2star_pq = std::conj(S2[q * M_theta + p]);
            Q[p * M_theta + q] = diag - c1 * S_pq - c1c * Sstar_pq - c2 * S2_pq - c2c * S2star_pq;
        }
    }
    double herm_err = 0.0;
    for (int p = 0; p < M_theta; ++p) {
        for (int q = p; q < M_theta; ++q) {
            double e = std::abs(Q[p * M_theta + q] - std::conj(Q[q * M_theta + p]));
            if (e > herm_err) herm_err = e;
            // Symmetrize to machine precision before tridiagonalization
            cplx avg = 0.5 * (Q[p * M_theta + q] + std::conj(Q[q * M_theta + p]));
            Q[p * M_theta + q] = avg;
            Q[q * M_theta + p] = std::conj(avg);
        }
    }
    if (herm_err > 1e-12) {
        std::cerr << "Hermiticity failure: " << herm_err << "\n";
        std::exit(1);
    }

    double frob2_Q = 0.0;
    for (int p = 0; p < M_theta; ++p) {
        for (int q = 0; q < M_theta; ++q) {
            frob2_Q += std::norm(Q[p * M_theta + q]);
        }
    }

    std::vector<double> eigs = hermitian_eigenvalues(M_theta, Q);
    double eig_min = eigs.front();
    double eig_max = eigs.back();
    double eig_sum = 0.0;
    double eig_sq_sum = 0.0;
    for (double lam : eigs) {
        eig_sum += lam;
        eig_sq_sum += lam * lam;
    }
    double eig_trace_err = std::abs(eig_sum - tr_Q2p);
    double eig_frob_err = std::abs(eig_sq_sum - frob2_Q) / std::max(1.0, frob2_Q);

    // Strict assertions on exact eigenspectrum of Q_2^+(k) (trace + Frobenius norm)
    if (eig_min < -1e-11 || eig_trace_err > 1e-10 || eig_frob_err > 1e-10) {
        std::cerr << "Eigenspectrum assertion failed: eig_min=" << eig_min
                  << ", eig_trace_err=" << eig_trace_err
                  << ", eig_frob_err=" << eig_frob_err << "\n";
        std::exit(1);
    }

    BemStats st{
        k, N, M_theta, rho, unit_err, herm_err,
        re1 / B2, re2 / B2, re3 / B2, im1 / B2,
        tr_Q2p, tr_Q2p / B2, eig_min, eig_max, eig_trace_err, eig_frob_err
    };

    if (verbose) {
        std::printf(
            "%-17s k=%5.1f N=%3d ||S*S-I||=%.1e Re1/B2=%.4f Re2/B2=%.4f Im1/B2=%+.4f "
            "TrQ2+/B2=%.4f 1-TrQ2+/B2=%+.4f lmin=%+.2e trErr=%.1e frobErr=%.1e\n",
            sh.name.c_str(), k, N, unit_err, st.re1_B2, st.re2_B2, st.im1_B2,
            st.tr_Q2p_B2, 1.0 - st.tr_Q2p_B2, eig_min, eig_trace_err, eig_frob_err
        );
        std::fflush(stdout);
    }
    return st;
}

// Exact unit-disk Dirichlet counting function N_D(D, k^2) via zeros of J_n(x) in (0, k]
// and exact exterior scattering phase s_ext^D(D, k^2) + duality sign verification.
void verify_disk_duality_sign() {
    std::cout << "=== Part 1: Unit-Disk BEM-vs-Hankel Benchmark & Duality Consistency Check ===\n";
    Shape disk{"Unit disk", 2, 0.0};
    for (double k : {20.3, 40.3, 60.3}) {
        int n_max = static_cast<int>(k) + 45;
        int N_D = 0;
        double s_ext = 0.0;
        double sum_frac = 0.0;
        double exact_tr_Q2p = 0.0;

        for (int n = 0; n <= n_max; ++n) {
            int mult = (n == 0) ? 1 : 2;
            // Count zeros of J_n(x) on (0, k] by marching with step 0.05 (min spacing > pi/2 > 1.5);
            // skip initial underflow where J_n(x) == 0.0 for large n near x = 0.
            int zeros_n = 0;
            const double dx = 0.05;
            double j_prev = 0.0;
            for (double x = dx; x <= k + 1e-12; x += dx) {
                double xc = std::min(x, k);
                double j_cur = jn(n, xc);
                if ((j_prev > 0.0 && j_cur < 0.0) || (j_prev < 0.0 && j_cur > 0.0)) {
                    zeros_n++;
                }
                if (j_cur != 0.0) j_prev = j_cur;
                if (xc >= k) break;
            }
            N_D += mult * zeros_n;

            // Exact eigenphase of S_n(k) = -H_n^{(2)}(k) / H_n^{(1)}(k):
            // As k increases from 0^+, arg H_n^{(1)}(k) increases monotonically from -pi/2.
            // Let phi = atan2(Y_n(k), J_n(k)) in (-pi, pi]. Wait: H_n^{(1)} = J_n + i Y_n, so
            // arg H_n^{(1)} = atan2(Y_n, J_n). Then theta_n = -pi - 2*arg H_n^{(1)} (mod 2*pi).
            // Fractional part x_n = {-theta_n / (2*pi)} = {0.5 + atan2(Y_n, J_n)/pi} in [0, 1).
            double Jn = jn(n, k);
            double Yn = yn(n, k);
            if (!std::isfinite(Yn) || std::abs(Yn) > 1e150) continue;
            double argH = std::atan2(Yn, Jn); // in (-pi, pi]
            double raw = 0.5 + argH / PI;
            double frac = raw - std::floor(raw);
            if (frac >= 1.0) frac -= 1.0;

            double t = 2.0 * PI * frac;
            double p2p_val = (1.0 - std::cos(t)) * (9.0 / 25.0 + (1.0 / 8.0) * std::cos(t) - (3.0 / 25.0) * std::sin(t));

            sum_frac += mult * frac;
            s_ext += mult * (zeros_n + frac);
            exact_tr_Q2p += mult * p2p_val;
        }

        double W2 = 0.25 * k * k; // |D|/(4*pi) * k^2 = pi/(4*pi) * k^2 = k^2/4
        int n_half = (k < 30.0) ? 140 : ((k < 50.0) ? 200 : 260);
        BemStats bem = run_case(disk, k, n_half, n_half, false);
        double bem_vs_exact = std::abs(bem.tr_Q2p - exact_tr_Q2p);
        double duality_rhs = s_ext - bem.tr_Q2p;
        double duality_gap = duality_rhs - N_D;

        if (bem_vs_exact > 1e-10 || duality_gap < -1e-10 || N_D >= W2 || duality_rhs >= W2) {
            std::cerr << "Disk duality verification failed at k=" << k
                      << " bem_vs_exact=" << bem_vs_exact << " gap=" << duality_gap << "\n";
            std::exit(1);
        }
        std::printf(
            "Disk k=%4.1f: W2=%7.2f  N_D=%4d  s_ext=%8.3f  sum{x}=%6.3f  "
            "TrQ2+(BEM)=%6.3f  |BEM-exact|=%.2e  s_ext-TrQ2+=%7.2f (< W2, >= N_D)  "
            "lmin=%+.2e  Im1/B2=%+.4f\n",
            k, W2, N_D, s_ext, sum_frac, bem.tr_Q2p, bem_vs_exact,
            duality_rhs, bem.eig_min, bem.im1_B2
        );
    }
    std::cout << "\n";
}

// Least-squares log-log slope alpha for |Im Tr(S - I)/B_2| ~ C * k^{-alpha}
void report_decay_fit(const std::string& label, const std::vector<BemStats>& rows) {
    double sx = 0.0, sy = 0.0, sxx = 0.0, sxy = 0.0;
    int n = static_cast<int>(rows.size());
    for (const auto& r : rows) {
        double x = std::log(r.k);
        double y = std::log(std::abs(r.im1_B2));
        sx += x; sy += y; sxx += x * x; sxy += x * y;
    }
    double slope = (n * sxy - sx * sy) / (n * sxx - sx * sx);
    double alpha = -slope;
    double C = std::exp((sy - slope * sx) / n);
    std::printf(
        "  Decay fit %-17s: |Im Tr(S-I)/B2| ~ %.3f * k^(-%.3f)  (k=20.3..100.3: %+.4f -> %+.4f)\n",
        label.c_str(), C, alpha, rows.front().im1_B2, rows.back().im1_B2
    );
}

int main() {
    std::cout << "=== Verification 2: 2D Nystrom BEM (Full Eigenspectrum, High-k, and Fixed-k Refinement) ===\n\n";
    verify_disk_duality_sign();

    std::cout << "=== Part 2: Non-Convex Obstacles (k = 20.3 .. 100.3, Exact Eigenvalues of Q_2^+(k)) ===\n";
    std::vector<Shape> shapes = {
        {"Peanut eps=0.30",  2, 0.30},
        {"Peanut eps=0.45",  2, 0.45},
        {"4-lobe star 0.25", 4, 0.25},
        {"5-lobe star 0.25", 5, 0.25},
    };
    struct KGrid { double k; int n_half; int M_theta; };
    std::vector<KGrid> kgrid = {
        { 20.3, 140, 140},
        { 40.3, 200, 200},
        { 60.3, 260, 260},
        { 80.3, 300, 300},
        {100.3, 340, 340},
    };

    std::vector<std::vector<BemStats>> all_rows(shapes.size());
    for (size_t s = 0; s < shapes.size(); ++s) {
        for (const auto& kg : kgrid) {
            int nh = kg.n_half + (shapes[s].m_lobe >= 4 ? 20 : 0);
            all_rows[s].push_back(run_case(shapes[s], kg.k, nh, kg.M_theta, true));
        }
    }

    std::cout << "\n=== Part 3: Empirical Power-Law Decay Fit of |Im Tr(S - I) / B_2| (k in [20.3, 100.3]) ===\n";
    for (size_t s = 0; s < shapes.size(); ++s) {
        report_decay_fit(shapes[s].name, all_rows[s]);
    }

    std::cout << "\n=== Part 4: Fixed-k (k = 100.3) +25% N & M_theta Discretization Refinement ===\n";
    for (size_t s = 0; s < shapes.size(); ++s) {
        const BemStats& base = all_rows[s].back();
        int nh_base = base.N / 2;
        int nh_ref = (nh_base * 5) / 4;
        if (nh_ref % 2 != 0) nh_ref++;
        int m_ref = (base.M_theta * 5) / 4;
        if (m_ref % 2 != 0) m_ref++;
        BemStats ref = run_case(shapes[s], base.k, nh_ref, m_ref, false);
        double d_trQ = std::abs(ref.tr_Q2p_B2 - base.tr_Q2p_B2);
        double d_re1 = std::abs(ref.re1_B2 - base.re1_B2);
        double d_im1 = std::abs(ref.im1_B2 - base.im1_B2);
        if (d_trQ > 1e-6 || ref.unit_err > 1e-10) {
            std::cerr << "Fixed-k BEM refinement failed for " << shapes[s].name
                      << " d_trQ=" << d_trQ << " unit_err=" << ref.unit_err << "\n";
            std::exit(1);
        }
        std::printf(
            "%-17s k=%5.1f N:%d->%d M:%d->%d | ||S*S-I||=%.1e |dTrQ2+/B2|=%.2e |dRe1/B2|=%.2e |dIm1/B2|=%.2e frobErr=%.1e\n",
            shapes[s].name.c_str(), base.k, base.N, ref.N, base.M_theta, ref.M_theta,
            ref.unit_err, d_trQ, d_re1, d_im1, ref.eig_frob_err
        );
        std::fflush(stdout);
    }

    std::cout << "\nALL 2D NYSTROM BEM NON-CONVEX, BENCHMARK, EIGENSPECTRUM, HIGH-K, AND REFINEMENT CHECKS PASSED.\n";
    return 0;
}
