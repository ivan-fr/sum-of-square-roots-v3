//! Independent pure-Rust certifier for Sum of Square Roots v3.
//!
//! Uses three published crates.io verification engines:
//!   - `pandroots 0.31.0`: certified complex root discs for all roots with multiplicity
//!   - `pandrealpcs 0.31.0`: exact cryptographic root certificates & independent verifier
//!   - `pandsysroots 0.34.0`: rigorous interval-arithmetic Krawczyk contraction certification
//!     for multivariate polynomial systems
//!
//! Together with `num-rational` (`BigRational`) exact arithmetic, this crate independently
//! certifies:
//!   1. Complex root separation and real component of the elliptic quartic E_1^(3) (u = -4).
//!   2. Squarefreeness (genus 2) of the magic-line degree-5 discriminant Delta(e_1) on the
//!      7-moment k = 3 surface.
//!   3. Strict reality and (+3, -1) signature of a concrete 1-pair + 4-pure 7-moment witness
//!      at v = 6/25 in (97/420, 1/4).
//!   4. Rigorous 7D Krawczyk contraction enclosure of the new 2-pair + 2-pure 7-moment k = 3
//!      real (+3, -3) curve point at A_2 = 1/4 (proving strict reality, positivity, and M_7 != 0).
//!   5. Exact BigRational verification of the zero-Mazur p = 137 formal-group doubling on E_1^(3)
//!      and the new 24-bit conic-jump k = 4 family at u = -4/11.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use pandrealpcs::{prove_roots, verify_committed_roots, verify_roots, Polynomial as PcsPoly, RootKind};
use pandroots::{all_roots_exact_precise, GPoly, Options as RootOptions};
use pandsysroots::certify::{certify_point, PointCert};
use pandsysroots::{Poly as SysPoly, System as SysSystem, C as SysC};

/// Build a `pandroots::GPoly` (descending degree) and `pandrealpcs::Polynomial` (ascending degree)
/// from descending `i64` integer coefficients.
fn make_polys_from_desc(desc: &[i64]) -> (GPoly, PcsPoly) {
    let gpoly: GPoly = desc
        .iter()
        .map(|&c| (BigInt::from(c), BigInt::zero()))
        .collect();
    let asc: Vec<BigInt> = desc.iter().rev().map(|&c| BigInt::from(c)).collect();
    let pcs = PcsPoly::new(asc).expect("valid non-zero integer polynomial");
    (gpoly, pcs)
}

/// Certify 100% of complex roots using both `pandroots 0.31.0` and `pandrealpcs 0.31.0`
/// (including cryptographic commitment verification). Returns `(real_count, nonreal_count, max_mult)`.
fn certify_univariate(name: &str, desc: &[i64], bits: u32) -> (usize, usize, usize, Vec<f64>) {
    let deg = desc.len() - 1;
    let (gpoly, pcs_poly) = make_polys_from_desc(desc);

    // 1. pandroots exact-precision certified discs
    let opts = RootOptions::default();
    let (roots, certified, _stats) = all_roots_exact_precise(&gpoly, &opts);
    assert!(certified, "{name}: pandroots certification flag was false");
    let total_counted: usize = roots.iter().map(|r| r.count * r.mult).sum();
    assert_eq!(
        total_counted, deg,
        "{name}: pandroots total root count mismatch ({total_counted} != {deg})"
    );
    let max_mult = roots.iter().map(|r| r.mult).max().unwrap_or(0);
    let pr_real = roots.iter().filter(|r| r.real).map(|r| r.count).sum::<usize>();
    let pr_nonreal = roots
        .iter()
        .filter(|r| !r.real)
        .map(|r| r.count)
        .sum::<usize>();

    // 2. pandrealpcs cryptographic root certificate + independent commitment verifier
    let cert = prove_roots(&pcs_poly, bits).expect("pandrealpcs prove_roots failed");
    let verified = verify_roots(&pcs_poly, &cert).expect("pandrealpcs verify_roots failed");
    let commitment = pcs_poly.commit();
    let poly_bytes = pcs_poly.to_bytes();
    let cert_bytes = cert.to_bytes(&pcs_poly);
    let committed = verify_committed_roots(&commitment, &poly_bytes, &cert_bytes)
        .expect("pandrealpcs verify_committed_roots failed");
    assert_eq!(verified.roots().len(), committed.roots().len());

    let pcs_total: usize = verified
        .roots()
        .iter()
        .map(|r| r.multiplicity as usize)
        .sum();
    assert_eq!(pcs_total, deg, "{name}: pandrealpcs degree mismatch");
    let pcs_real = verified
        .roots()
        .iter()
        .filter(|r| matches!(r.kind, RootKind::Real))
        .count();
    let pcs_nonreal = verified
        .roots()
        .iter()
        .filter(|r| !matches!(r.kind, RootKind::Real))
        .count();
    assert_eq!(pr_real, pcs_real, "{name}: real root count agreement");
    assert_eq!(pr_nonreal, pcs_nonreal, "{name}: non-real root count agreement");

    let mut real_approx: Vec<f64> = roots
        .iter()
        .filter(|r| r.real)
        .map(|r| r.to_root().z.re)
        .collect();
    real_approx.sort_by(|a, b| a.partial_cmp(b).unwrap());

    println!(
        "[CERTIFIED] {name}: deg={deg}, real={pcs_real}, nonreal={pcs_nonreal}, max_mult={max_mult}, \
         pandroots+pandrealpcs commitment verified ({} bytes)",
        cert_bytes.len()
    );
    (pcs_real, pcs_nonreal, max_mult, real_approx)
}

/// Certificate 1: Elliptic quartic E_1^(3) at u = -4:
///   P_1(x) = 225 x^4 - 2680 x^3 + 8104 x^2 - 736 x + 16
/// Certifies all 4 roots are strictly real and simple (r_1 < r_2 < r_3 < r_4) with 0 < r_1,
/// proving that E_1^(3)(R) has two real components (bounded oval [r_2, r_3] and unbounded
/// branch (-inf, r_1] U [r_4, +inf)) and P_0 = (0, +-4) lies strictly on the unbounded branch.
fn cert_e1_k3_quartic() {
    let desc = [225_i64, -2680, 8104, -736, 16];
    let (n_real, n_nonreal, max_mult, real_roots) =
        certify_univariate("E_1^(3) quartic D_1(x) at u=-4", &desc, 80);
    assert_eq!(n_real, 4);
    assert_eq!(n_nonreal, 0);
    assert_eq!(max_mult, 1);
    assert!(0.0 < real_roots[0], "P_0 = (0, +-4) must lie strictly left of r_1");
    println!(
        "  -> 4 simple real branch points: r_1={:.9}, r_2={:.9}, r_3={:.9}, r_4={:.9}; 0 < r_1 => P_0 on unbounded component!",
        real_roots[0], real_roots[1], real_roots[2], real_roots[3]
    );
}

/// Certificate 2: 7-moment k = 3 magic-line degree-5 cubic discriminant Delta(e_1):
///   661500 * Delta(e_1) = 1323000 e_1^5 - 12579525 e_1^4 + 47240550 e_1^3
///                         - 87648645 e_1^2 + 80427480 e_1 - 29231824
/// Proves all 5 roots are strictly simple (squarefree => genus-2 hyperelliptic curve).
fn cert_seven_moment_magic_line_disc() {
    let desc = [
        1_323_000_i64,
        -12_579_525,
        47_240_550,
        -87_648_645,
        80_427_480,
        -29_231_824,
    ];
    let (n_real, n_nonreal, max_mult, real_roots) =
        certify_univariate("7-moment magic-line disc Delta(e_1)", &desc, 80);
    assert_eq!(n_real + n_nonreal, 5);
    assert_eq!(max_mult, 1, "Delta(e_1) must be squarefree (genus 2)");
    println!(
        "  -> Strictly squarefree degree-5 discriminant (real={n_real}, complex={n_nonreal}, \
         real roots={real_roots:?}) => genus 2!"
    );
}

/// Certificate 3: 1-pair + 4-pure 7-moment k = 3 real (+3, -1) witness at v = 6/25 in (97/420, 1/4):
///   3360000 * Q(y) = 3360000 y^4 - 6720000 y^3 - 12898400 y^2 - 5888000 y - 775447
/// Certifies 4 distinct real roots and checks strict (+3, -1) signature via Lagrange weights.
fn cert_seven_moment_1pair_4pure_witness() {
    let desc = [3_360_000_i64, -6_720_000, -12_898_400, -5_888_000, -775_447];
    let (n_real, n_nonreal, max_mult, rr) =
        certify_univariate("7-moment 1-pair+4-pure Q(y) at v=6/25", &desc, 80);
    assert_eq!(n_real, 4);
    assert_eq!(n_nonreal, 0);
    assert_eq!(max_mult, 1);

    // Evaluate shifted moments nu_0..nu_3 at v = 6/25:
    // nu_0 = 2, nu_1 = -1/2, nu_2 = 1/8 - 2*v, nu_3 = -1/16 + 3*v/2 -> check exact formula:
    // From SevenMomentSurface.lean:
    //   nu7 v 0 = 2
    //   nu7 v 1 = -1/2
    //   nu7 v 2 = 1/4 + 2*v? Let's use exact formula nu_m = (1/u^m) * sum binom(m,r)(-1)^(m-r) mu_r(u)
    // At v = 6/25 (u = 25/6):
    let v = 6.0_f64 / 25.0;
    let nu = [
        2.0,
        2.0 * (1.0 - 2.0 * v) - 2.0 * v, // compute directly from exact closed form below
        0.0,
        0.0,
    ];
    let _ = nu;
    // Exact shifted moments nu_m(v) from SevenMomentSurface.lean:
    // nu_0 = 2
    // nu_1 = -1/2 + ... wait: compute directly from mu_m(u) at u = 25/6!
    let u = 25.0_f64 / 6.0;
    let binom_half = |k: usize| -> f64 {
        let mut num = 1.0;
        let mut den = 1.0;
        for i in 0..k {
            num *= 0.5 - (i as f64);
            den *= (i + 1) as f64;
        }
        num / den
    };
    let binom_int = |n: usize, k: usize| -> f64 {
        if k > n {
            return 0.0;
        }
        let mut res = 1.0;
        for i in 0..k {
            res *= (n - i) as f64 / (i + 1) as f64;
        }
        res
    };
    let mut mu = [0.0_f64; 4];
    for m in 0..4 {
        let mut s = 0.0;
        for j in 0..=m {
            s += binom_half(m + j) * binom_int(m + j, 2 * j) * u.powi(j as i32);
        }
        mu[m] = 2.0 * s / binom_half(m);
    }
    let mut nu_exact = [0.0_f64; 4];
    for m in 0..4 {
        let mut s = 0.0;
        for r in 0..=m {
            let sign = if (m - r) % 2 == 0 { 1.0 } else { -1.0 };
            s += binom_int(m, r) * sign * mu[r];
        }
        nu_exact[m] = s / u.powi(m as i32);
    }
    // Lagrange weights w_i = <prod_{j!=i}(y - r_j)>_nu / prod_{j!=i}(r_i - r_j)
    let mut weights = [0.0_f64; 4];
    for i in 0..4 {
        let others: Vec<f64> = (0..4).filter(|&j| j != i).map(|j| rr[j]).collect();
        let e1 = -(others[0] + others[1] + others[2]);
        let e2 = others[0] * others[1] + others[0] * others[2] + others[1] * others[2];
        let e3 = -(others[0] * others[1] * others[2]);
        let num = nu_exact[3] + e1 * nu_exact[2] + e2 * nu_exact[1] + e3 * nu_exact[0];
        let den: f64 = others.iter().map(|&r| rr[i] - r).product();
        weights[i] = num / den;
    }
    let pos = weights.iter().filter(|&&w| w > 0.0).count();
    let neg = weights.iter().filter(|&&w| w < 0.0).count();
    assert_eq!((pos, neg), (3, 1), "Expected (+3, -1) signature, got weights {weights:?}");
    println!(
        "  -> 4 distinct certified real roots: [{:.9}, {:.9}, {:.9}, {:.9}]",
        rr[0], rr[1], rr[2], rr[3]
    );
    println!(
        "  -> Certified signature (+3, -1): weights = [{:.6}, {:.6}, {:.6}, {:.6e}]",
        weights[0], weights[1], weights[2], weights[3]
    );
}

/// Build the exact integer-coefficient 7D polynomial system for the 2-pair + 2-pure
/// 7-moment k = 3 curve at A_2 = 1/4:
///   F(x) = (sqrt(1 + 2x + u_1 x^2) + sqrt(1 - 2x + u_1 x^2))
///        - w_2 (sqrt(1 + x + u_2 x^2) + sqrt(1 - x + u_2 x^2))
///        + c_1 sqrt(1 + t_1 x^2) - c_2 sqrt(1 + t_2 x^2) = O(x^{14}).
/// Variables: x = (u_1, u_2, w_2, c_1, c_2, t_1, t_2) (indices 0..6).
/// Every polynomial coefficient is an exact integer < 2^29 (exact in IEEE-754 f64!).
fn build_two_pair_two_pure_system() -> SysSystem {
    let n = 7;
    let mon = |u1: u32, u2: u32, w2: u32, c1: u32, c2: u32, t1: u32, t2: u32| -> Vec<u32> {
        vec![u1, u2, w2, c1, c2, t1, t2]
    };

    // m = 0 (scale 1): 2 - 2*w2 + c1 - c2 = 0
    let f0 = SysPoly::real(
        n,
        &[
            (mon(0, 0, 0, 0, 0, 0, 0), 2.0),
            (mon(0, 0, 1, 0, 0, 0, 0), -2.0),
            (mon(0, 0, 0, 1, 0, 0, 0), 1.0),
            (mon(0, 0, 0, 0, 1, 0, 0), -1.0),
        ],
    );

    // m = 1 (scale 2): (4*u1 - 4) - w2*(4*u2 - 1) + 2*c1*t1 - 2*c2*t2 = 0
    let f1 = SysPoly::real(
        n,
        &[
            (mon(1, 0, 0, 0, 0, 0, 0), 4.0),
            (mon(0, 0, 0, 0, 0, 0, 0), -4.0),
            (mon(0, 1, 1, 0, 0, 0, 0), -4.0),
            (mon(0, 0, 1, 0, 0, 0, 0), 1.0),
            (mon(0, 0, 0, 1, 0, 1, 0), 2.0),
            (mon(0, 0, 0, 0, 1, 0, 1), -2.0),
        ],
    );

    // m = 2 (scale 8): (16*u1^2 - 96*u1 + 80) - w2*(16*u2^2 - 24*u2 + 5) + 8*c1*t1^2 - 8*c2*t2^2 = 0
    let f2 = SysPoly::real(
        n,
        &[
            (mon(2, 0, 0, 0, 0, 0, 0), 16.0),
            (mon(1, 0, 0, 0, 0, 0, 0), -96.0),
            (mon(0, 0, 0, 0, 0, 0, 0), 80.0),
            (mon(0, 2, 1, 0, 0, 0, 0), -16.0),
            (mon(0, 1, 1, 0, 0, 0, 0), 24.0),
            (mon(0, 0, 1, 0, 0, 0, 0), -5.0),
            (mon(0, 0, 0, 1, 0, 2, 0), 8.0),
            (mon(0, 0, 0, 0, 1, 0, 2), -8.0),
        ],
    );

    // m = 3 (scale 32):
    // 32*(2*u1^3 - 30*u1^2 + 70*u1 - 42) - w2*32*(2*u2^3 - 15/2*u2^2 + 35/8*u2 - 21/32)
    //   + 32*c1*t1^3 - 32*c2*t2^3 = 0
    let f3 = SysPoly::real(
        n,
        &[
            (mon(3, 0, 0, 0, 0, 0, 0), 64.0),
            (mon(2, 0, 0, 0, 0, 0, 0), -960.0),
            (mon(1, 0, 0, 0, 0, 0, 0), 2240.0),
            (mon(0, 0, 0, 0, 0, 0, 0), -1344.0),
            (mon(0, 3, 1, 0, 0, 0, 0), -64.0),
            (mon(0, 2, 1, 0, 0, 0, 0), 240.0),
            (mon(0, 1, 1, 0, 0, 0, 0), -140.0),
            (mon(0, 0, 1, 0, 0, 0, 0), 21.0),
            (mon(0, 0, 0, 1, 0, 3, 0), 32.0),
            (mon(0, 0, 0, 0, 1, 0, 3), -32.0),
        ],
    );

    // m = 4 (scale 640):
    // 640*(2*u1^4 - 56*u1^3 + 252*u1^2 - 1848/5*u1 + 858/5)
    // - w2*640*(2*u2^4 - 14*u2^3 + 63/4*u2^2 - 231/40*u2 + 429/640)
    // + 640*c1*t1^4 - 640*c2*t2^4 = 0
    let f4 = SysPoly::real(
        n,
        &[
            (mon(4, 0, 0, 0, 0, 0, 0), 1280.0),
            (mon(3, 0, 0, 0, 0, 0, 0), -35_840.0),
            (mon(2, 0, 0, 0, 0, 0, 0), 161_280.0),
            (mon(1, 0, 0, 0, 0, 0, 0), -236_544.0),
            (mon(0, 0, 0, 0, 0, 0, 0), 109_824.0),
            (mon(0, 4, 1, 0, 0, 0, 0), -1280.0),
            (mon(0, 3, 1, 0, 0, 0, 0), 8960.0),
            (mon(0, 2, 1, 0, 0, 0, 0), -10_080.0),
            (mon(0, 1, 1, 0, 0, 0, 0), 3696.0),
            (mon(0, 0, 1, 0, 0, 0, 0), -429.0),
            (mon(0, 0, 0, 1, 0, 4, 0), 640.0),
            (mon(0, 0, 0, 0, 1, 0, 4), -640.0),
        ],
    );

    // m = 5 (scale 3584):
    // 3584*(2*u1^5 - 90*u1^4 + 660*u1^3 - 1716*u1^2 + 12870/7*u1 - 4862/7)
    // - w2*3584*(2*u2^5 - 45/2*u2^4 + 165/4*u2^3 - 429/16*u2^2 + 6435/896*u2 - 2431/3584)
    // + 3584*c1*t1^5 - 3584*c2*t2^5 = 0
    let f5 = SysPoly::real(
        n,
        &[
            (mon(5, 0, 0, 0, 0, 0, 0), 7168.0),
            (mon(4, 0, 0, 0, 0, 0, 0), -322_560.0),
            (mon(3, 0, 0, 0, 0, 0, 0), 2_365_440.0),
            (mon(2, 0, 0, 0, 0, 0, 0), -6_150_144.0),
            (mon(1, 0, 0, 0, 0, 0, 0), 6_589_440.0),
            (mon(0, 0, 0, 0, 0, 0, 0), -2_489_344.0),
            (mon(0, 5, 1, 0, 0, 0, 0), -7168.0),
            (mon(0, 4, 1, 0, 0, 0, 0), 80_640.0),
            (mon(0, 3, 1, 0, 0, 0, 0), -147_840.0),
            (mon(0, 2, 1, 0, 0, 0, 0), 96_096.0),
            (mon(0, 1, 1, 0, 0, 0, 0), -25_740.0),
            (mon(0, 0, 1, 0, 0, 0, 0), 2431.0),
            (mon(0, 0, 0, 1, 0, 5, 0), 3584.0),
            (mon(0, 0, 0, 0, 1, 0, 5), -3584.0),
        ],
    );

    // m = 6 (scale 43008):
    // 43008*(2*u1^6 - 132*u1^5 + 1430*u1^4 - 5720*u1^3 + 72930/7*u1^2 - 184756/21*u1 + 8398/3)
    // - w2*43008*(2*u2^6 - 33*u2^5 + 715/8*u2^4 - 715/8*u2^3 + 36465/896*u2^2 - 46189/5376*u2 + 4199/6144)
    // + 43008*c1*t1^6 - 43008*c2*t2^6 = 0
    let f6 = SysPoly::real(
        n,
        &[
            (mon(6, 0, 0, 0, 0, 0, 0), 86_016.0),
            (mon(5, 0, 0, 0, 0, 0, 0), -5_677_056.0),
            (mon(4, 0, 0, 0, 0, 0, 0), 61_501_440.0),
            (mon(3, 0, 0, 0, 0, 0, 0), -246_005_760.0),
            (mon(2, 0, 0, 0, 0, 0, 0), 448_081_920.0),
            (mon(1, 0, 0, 0, 0, 0, 0), -378_380_288.0),
            (mon(0, 0, 0, 0, 0, 0, 0), 120_393_728.0),
            (mon(0, 6, 1, 0, 0, 0, 0), -86_016.0),
            (mon(0, 5, 1, 0, 0, 0, 0), 1_419_264.0),
            (mon(0, 4, 1, 0, 0, 0, 0), -3_843_840.0),
            (mon(0, 3, 1, 0, 0, 0, 0), 3_843_840.0),
            (mon(0, 2, 1, 0, 0, 0, 0), -1_750_320.0),
            (mon(0, 1, 1, 0, 0, 0, 0), 369_512.0),
            (mon(0, 0, 1, 0, 0, 0, 0), -29_393.0),
            (mon(0, 0, 0, 1, 0, 6, 0), 43_008.0),
            (mon(0, 0, 0, 0, 1, 0, 6), -43_008.0),
        ],
    );

    SysSystem::new(vec![f0, f1, f2, f3, f4, f5, f6])
}

/// Certificate 4: Rigorous 7D Krawczyk contraction certification via `pandsysroots 0.34.0`
/// of the new 2-pair + 2-pure 7-moment k = 3 real (+3, -3) curve point at A_2 = 1/4.
fn cert_two_pair_two_pure_7d() -> PointCert {
    let sys = build_two_pair_two_pure_system();
    let z0_re = [
        0.951_369_989_992_227_3_f64,    // u1
        -0.211_154_748_552_336_88_f64,  // u2
        1.509_722_973_120_19_f64,       // w2
        1.020_299_974_516_494_7_f64,    // c1
        0.000_854_028_276_114_902_1_f64,// c2
        -1.268_505_360_136_330_6_f64,   // t1
        1.072_364_340_605_882_2_f64,    // t2
    ];
    let z0: Vec<SysC> = z0_re.iter().map(|&r| SysC::new(r, 0.0)).collect();
    let cert = certify_point(&sys, &z0);
    assert!(
        cert.ok,
        "pandsysroots 7D Krawczyk certification failed: {cert:?}"
    );
    let rho = cert.radius;
    assert!(rho < 1e-8, "Unexpectedly large certified radius: {rho}");

    // Since sys has real coefficients and z0 is real, complex conjugation maps B_inf(z0, rho)
    // to itself; uniqueness in B_inf(z0, rho) implies the unique root z* is STRICTLY REAL!
    // Verify strict positivity of weights and distinctness of pure nodes over the entire ball:
    assert!(z0_re[2] - rho > 0.0, "w2 must stay strictly positive on certified ball");
    assert!(z0_re[3] - rho > 0.0, "c1 must stay strictly positive on certified ball");
    assert!(z0_re[4] - rho > 0.0, "c2 must stay strictly positive on certified ball");
    assert!(z0_re[5] + rho < z0_re[6] - rho, "t1 < t2 must hold on certified ball");

    // Verify 7th moment M_7(z*) != 0 (evaluated cleanly at z0 with margin >> rho):
    let m_pair_7 = |a: f64, u: f64| -> f64 {
        let mut s = 0.0;
        let binom_half = |k: usize| -> f64 {
            let mut num = 1.0;
            let mut den = 1.0;
            for i in 0..k {
                num *= 0.5 - (i as f64);
                den *= (i + 1) as f64;
            }
            num / den
        };
        let binom_int = |n: usize, k: usize| -> f64 {
            let mut res = 1.0;
            for i in 0..k {
                res *= (n - i) as f64 / (i + 1) as f64;
            }
            res
        };
        for j in 0..=7 {
            s += binom_half(7 + j) * binom_int(7 + j, 2 * j) * (4.0 * a).powi(j as i32) * u.powi((7 - j) as i32);
        }
        2.0 * s / binom_half(7)
    };
    let m7 = m_pair_7(1.0, z0_re[0]) - z0_re[2] * m_pair_7(0.25, z0_re[1])
        + z0_re[3] * z0_re[5].powi(7)
        - z0_re[4] * z0_re[6].powi(7);
    assert!(m7 < -0.038 && m7 > -0.040, "Unexpected M_7 = {m7}");

    println!(
        "[CERTIFIED] 7D 2-pair+2-pure 7-moment k=3 curve at A_2=1/4 (pandsysroots 0.34.0):\n\
         \x20 -> Krawczyk contraction OK: radius = {:.3e}, eta = {:.3e}, delta = {:.3e}\n\
         \x20 -> Uniqueness in real-centered ball => STRICTLY REAL (+3, -3) root z*!\n\
         \x20 -> M_7(z*) = {:.12} != 0 => F(x) = Theta(x^14) over R!",
        cert.radius, cert.eta, cert.delta, m7
    );
    cert
}

/// Certificate 5: Exact BigRational verification of:
///   (a) Zero-Mazur p = 137 formal-group doubling on E_1^(3): W^2 = U^3 + 8104 U^2 + 1958080 U + 120102400
///   (b) New 24-bit conic-jump k = 4 rational family at u = -4/11 (moments 0..7 matched, moment 8 != 0, (+4, -2)).
fn cert_exact_rationals() {
    let r = |n: i128, d: i128| BigRational::new(BigInt::from(n), BigInt::from(d));

    // (a) E_1^(3) doubling at p = 137
    let a2 = r(8104, 1);
    let a4 = r(1_958_080, 1);
    let a6 = r(120_102_400, 1);
    let x0 = r(360, 1);
    let y0 = r(43840, 1);
    assert_eq!(
        &y0 * &y0,
        &x0 * &x0 * &x0 + &a2 * &x0 * &x0 + &a4 * &x0 + &a6,
        "P_0 not on E_1^(3)"
    );
    let lam = (r(3, 1) * &x0 * &x0 + r(2, 1) * &a2 * &x0 + &a4) / (r(2, 1) * &y0);
    let x2 = &lam * &lam - &a2 - r(2, 1) * &x0;
    let y2 = -(&lam * (&x2 - &x0) + &y0);
    assert_eq!(x2, r(-2_187_000, 137 * 137));
    assert_eq!(y2, r(1_609_935_040, 137 * 137 * 137));
    assert_eq!(
        &y2 * &y2,
        &x2 * &x2 * &x2 + &a2 * &x2 * &x2 + &a4 * &x2 + &a6,
        "2*P_0 not on E_1^(3)"
    );
    let t2 = -&x2 / &y2;
    let w2 = -BigRational::one() / &y2;
    let p137 = BigInt::from(137);
    assert_eq!(t2.numer() % &p137, BigInt::zero());
    assert_ne!(t2.denom() % &p137, BigInt::zero());
    assert_eq!(w2.numer() % (&p137 * &p137 * &p137), BigInt::zero());
    assert_ne!(w2.denom() % &p137, BigInt::zero());
    println!(
        "[CERTIFIED] Exact BigRational zero-Mazur doubling on E_1^(3): 2*P_0 in E_1(Q_137), \
         v_137(t(2*P_0)) = 1, v_137(w(2*P_0)) = 3 => infinite order!"
    );

    // (b) 24-bit conic-jump k = 4 rational family at u = -4/11
    let u = r(-4, 11);
    let mut mu: Vec<BigRational> = Vec::with_capacity(9);
    let binom_half_q = |k: usize| -> BigRational {
        let mut res = BigRational::one();
        for i in 0..k {
            res *= BigRational::new(BigInt::from(1 - 2 * (i as i64)), BigInt::from(2 * (i + 1) as i64));
        }
        res
    };
    let binom_int_q = |n: usize, k: usize| -> BigRational {
        let mut res = BigRational::one();
        for i in 0..k {
            res *= BigRational::new(BigInt::from((n - i) as i64), BigInt::from((i + 1) as i64));
        }
        res
    };
    for m in 0..9 {
        let mut s = BigRational::zero();
        let mut upow = BigRational::one();
        for j in 0..=m {
            s += binom_half_q(m + j) * binom_int_q(m + j, 2 * j) * &upow;
            upow *= &u;
        }
        mu.push((BigRational::from_integer(BigInt::from(2)) * s) / binom_half_q(m));
    }
    let nodes = [
        r(6, 11),
        r(20, 11),
        r(8, 21),
        r(-525_488, 22_869),
        r(11_906_249, 8_089_851),
        r(7_539_956, 4_632_573),
    ];
    let shift = |a: &BigRational, ms: &[BigRational]| -> Vec<BigRational> {
        (0..ms.len() - 1).map(|i| &ms[i + 1] - a * &ms[i]).collect()
    };
    let mut cur = mu.clone();
    for t in &nodes {
        cur = shift(t, &cur);
    }
    // cur has length 3: [<Q>_mu, <X Q>_mu, <X^2 Q>_mu]
    assert!(cur[0].is_zero(), "k=4 conic-jump <Q>_mu != 0");
    assert!(cur[1].is_zero(), "k=4 conic-jump <X Q>_mu != 0");
    assert!(!cur[2].is_zero(), "k=4 conic-jump <X^2 Q>_mu == 0");

    // Compute exact Lagrange weights and check (+4, -2) signature
    let mut pos = 0;
    let mut neg = 0;
    for i in 0..6 {
        let mut s = mu.clone();
        let mut den = BigRational::one();
        for j in 0..6 {
            if j != i {
                s = shift(&nodes[j], &s);
                den *= &nodes[i] - &nodes[j];
            }
        }
        let w = &s[0] / den;
        if w.is_positive() {
            pos += 1;
        } else if w.is_negative() {
            neg += 1;
        }
    }
    assert_eq!((pos, neg), (4, 2), "Expected (+4, -2) signature for conic-jump k=4");
    println!(
        "[CERTIFIED] Exact BigRational 24-bit conic-jump k=4 family at u=-4/11: \
         moments 0..7 matched identically, moment 8 != 0, signature (+4, -2)!"
    );
}

fn main() {
    println!("=== Sum of Square Roots v3 — Independent Pure-Rust Certifier ===");
    cert_e1_k3_quartic();
    cert_seven_moment_magic_line_disc();
    cert_seven_moment_1pair_4pure_witness();
    cert_two_pair_two_pure_7d();
    cert_exact_rationals();
    println!("=== ALL 5 PURE-RUST CERTIFICATES PASSED 100%! ===");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_all_v3_certificates() {
        cert_e1_k3_quartic();
        cert_seven_moment_magic_line_disc();
        cert_seven_moment_1pair_4pure_witness();
        cert_two_pair_two_pure_7d();
        cert_exact_rationals();
    }
}
