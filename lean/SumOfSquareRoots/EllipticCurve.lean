import Mathlib

namespace SumOfSquareRoots

/-!
# Formal-Group Non-Torsion, Zero-Mazur Infinite Order on $E_1^{(3)}$,
# Universal 3-Torsion Derivative, and Kronecker Density

This file formalizes the core arithmetic-geometric engine of the general-$k$
elliptic-curve construction in pure Lean 4.36.0 + Mathlib, **completely eliminating
Mazur's Torsion Theorem** on the base elliptic curve $E_1^{(3)}$:

1. **Elementary $p$-adic formal-group torsion-free theorem (`formal_group_torsion_free`):**
   On *any* integral short Weierstrass elliptic curve $y^2 = x^3 + a_2 x^2 + a_4 x + a_6$
   ($a_2, a_4, a_6 \in \mathbb{Z}$) and *any* odd prime $p \ge 3$, every rational point
   $P = (x, y) \in E(\mathbb{Q})$ lying in the $p$-adic formal kernel $E_r(\mathbb{Q}_p)$
   with exact $p$-adic valuation $v_p(t(P)) = r \ge 1$ ($t(P) = -x/y \in p^r \mathbb{Z}_{(p)} \setminus p^{r+1} \mathbb{Z}_{(p)}$,
   $w(P) = -1/y \in p^{3r} \mathbb{Z}_{(p)}$) has **strictly infinite order**:
   $n \cdot P \neq \mathcal{O}$ for every integer $n \ge 1$.
2. **Zero-Mazur infinite order on $E_1^{(3)}(\mathbb{Q})$ (`e1_k3_infinite_order`):**
   On the exact integral Weierstrass model $W^2 = U^3 + 8104 U^2 + 1958080 U + 120102400$
   of the base quartic $E_1^{(3)}$ at $u = -4$, the rational point $P_0 = (360, 43840)$
   doubles to $2 P_0 = (-2187000 / 137^2,\, 1609935040 / 137^3)$, which lies in
   $E_1(\mathbb{Q}_{137})$ at the odd prime $p = 137$ with exact valuation $r = 1$.
   Hence $n \cdot P_0 \neq \mathcal{O}$ for *every* $n \ge 1$ (zero Mazur!).
3. **Universal 3-torsion derivative (`universal_psi3_derivative`):**
   Pure Lean 4 dual-number proof of Lemma 2.3(2): for *every* valid $m$-solution,
   $\psi_3(0) = 0$ and $\psi_3'(0) = 196608\, a\, \delta_Q^{10}\, n_1\, c_0^5$.
4. **Elementary Kronecker density (`kronecker_dense_mod_one`):**
   Pigeonhole proof that for any infinite-order angle $\alpha \in \mathbb{R}$
   ($n \alpha \notin \mathbb{Z}$ for all $n \ge 1$), $\{m \alpha \bmod 1 : m \ge 1\}$
   is dense in $\mathbb{R}/\mathbb{Z}$.
-/

/-! ## Part 1: Elementary $p$-adic divisibility in $\mathbb{Q}$ -/

/-- `PadicDiv p r q` asserts that $q \in p^r \mathbb{Z}_{(p)}$, i.e., $q = p^r a / b$
    for integers $a, b \in \mathbb{Z}$ with $p \nmid b$. -/
def PadicDiv (p r : ℕ) (q : ℚ) : Prop :=
  ∃ a b : ℤ, ¬((p : ℤ) ∣ b) ∧ q = (p : ℚ) ^ r * (a : ℚ) / (b : ℚ)

namespace PadicDiv

lemma b_ne_zero {p : ℕ} (_hp : Nat.Prime p) {b : ℤ} (hb : ¬((p : ℤ) ∣ b)) : (b : ℚ) ≠ 0 := by
  intro h
  have hb0 : b = 0 := Int.cast_eq_zero.mp h
  exact hb (hb0 ▸ dvd_zero _)

lemma zero (p r : ℕ) (hp : Nat.Prime p) : PadicDiv p r 0 := by
  refine ⟨0, 1, ?_, by simp⟩
  intro h
  have h1 : (p : ℕ) ∣ 1 := Int.natCast_dvd_natCast.mp h
  exact Nat.not_dvd_of_pos_of_lt (by omega) hp.one_lt h1

lemma of_int (p : ℕ) (hp : Nat.Prime p) (n : ℤ) : PadicDiv p 0 (n : ℚ) := by
  refine ⟨n, 1, ?_, by simp⟩
  intro h
  have h1 : (p : ℕ) ∣ 1 := Int.natCast_dvd_natCast.mp h
  exact Nat.not_dvd_of_pos_of_lt (by omega) hp.one_lt h1

lemma mono {p r₁ r₂ : ℕ} {q : ℚ} (hle : r₁ ≤ r₂) (hq : PadicDiv p r₂ q) :
    PadicDiv p r₁ q := by
  rcases hq with ⟨a, b, hb, rfl⟩
  refine ⟨(p : ℤ) ^ (r₂ - r₁) * a, b, hb, ?_⟩
  push_cast
  have hpow : (p : ℚ) ^ r₁ * (p : ℚ) ^ (r₂ - r₁) = (p : ℚ) ^ r₂ := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [← mul_assoc, hpow]

lemma neg {p r : ℕ} {q : ℚ} (hq : PadicDiv p r q) : PadicDiv p r (-q) := by
  rcases hq with ⟨a, b, hb, rfl⟩
  refine ⟨-a, b, hb, ?_⟩
  push_cast; ring

lemma add {p r : ℕ} (hp : Nat.Prime p) {q₁ q₂ : ℚ}
    (h₁ : PadicDiv p r q₁) (h₂ : PadicDiv p r q₂) : PadicDiv p r (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hb12 : ¬((p : ℤ) ∣ b₁ * b₂) := fun h =>
    (hpZ.dvd_mul.mp h).elim hb₁ hb₂
  have hb1q : (b₁ : ℚ) ≠ 0 := b_ne_zero hp hb₁
  have hb2q : (b₂ : ℚ) ≠ 0 := b_ne_zero hp hb₂
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, hb12, ?_⟩
  push_cast
  field_simp [hb1q, hb2q]

lemma sub {p r : ℕ} (hp : Nat.Prime p) {q₁ q₂ : ℚ}
    (h₁ : PadicDiv p r q₁) (h₂ : PadicDiv p r q₂) : PadicDiv p r (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add hp h₂.neg

lemma mul {p r₁ r₂ : ℕ} (hp : Nat.Prime p) {q₁ q₂ : ℚ}
    (h₁ : PadicDiv p r₁ q₁) (h₂ : PadicDiv p r₂ q₂) : PadicDiv p (r₁ + r₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hb12 : ¬((p : ℤ) ∣ b₁ * b₂) := fun h =>
    (hpZ.dvd_mul.mp h).elim hb₁ hb₂
  refine ⟨a₁ * a₂, b₁ * b₂, hb12, ?_⟩
  push_cast
  rw [pow_add]
  ring

lemma mul_int {p r : ℕ} (hp : Nat.Prime p) (c : ℤ) {q : ℚ} (hq : PadicDiv p r q) :
    PadicDiv p r ((c : ℚ) * q) := by
  simpa using (of_int p hp c).mul hp hq

lemma pow {p r : ℕ} (hp : Nat.Prime p) {q : ℚ} (hq : PadicDiv p r q) (k : ℕ) :
    PadicDiv p (k * r) (q ^ k) := by
  induction k with
  | zero => simpa using of_int p hp 1
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hp hq

lemma not_one {p r : ℕ} (hp : Nat.Prime p) (hr : 1 ≤ r) : ¬PadicDiv p r 1 := by
  rintro ⟨a, b, hb, h⟩
  have hbq : (b : ℚ) ≠ 0 := b_ne_zero hp hb
  have hq : (b : ℚ) = (p : ℚ) ^ r * (a : ℚ) := by
    have := (eq_div_iff hbq).mp h
    linarith
  have hZ : b = (p : ℤ) ^ r * a := by
    exact_mod_cast hq
  have hp_dvd_pow : (p : ℤ) ∣ (p : ℤ) ^ r := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    rw [pow_succ]; exact dvd_mul_left _ _
  exact hb (hZ ▸ dvd_mul_of_dvd_left hp_dvd_pow a)

lemma one_add_ne_zero {p : ℕ} (hp : Nat.Prime p) {u : ℚ} (hu : PadicDiv p 1 u) :
    1 + u ≠ 0 := by
  intro h
  have : u = -1 := by linarith
  have h1 : PadicDiv p 1 1 := by
    simpa [this] using hu.neg
  exact not_one hp le_rfl h1

lemma div_one_add {p r : ℕ} (hp : Nat.Prime p) {q u : ℚ}
    (hq : PadicDiv p r q) (hu : PadicDiv p 1 u) :
    PadicDiv p r (q / (1 + u)) := by
  rcases hq with ⟨a, b, hb, rfl⟩
  rcases hu with ⟨c, d, hd, rfl⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hbd : ¬((p : ℤ) ∣ b * (d + (p : ℤ) * c)) := by
    intro h
    rcases hpZ.dvd_mul.mp h with h1 | h2
    · exact hb h1
    · have : (p : ℤ) ∣ d := by
        have hsub := dvd_sub h2 (dvd_mul_right (p : ℤ) c)
        simpa using hsub
      exact hd this
  have hbq : (b : ℚ) ≠ 0 := b_ne_zero hp hb
  have hdq : (d : ℚ) ≠ 0 := b_ne_zero hp hd
  have hden : (d : ℚ) + (p : ℚ) * (c : ℚ) ≠ 0 := by
    intro hz
    have hZ : d + (p : ℤ) * c = 0 := by exact_mod_cast hz
    exact hbd (hZ ▸ by simp)
  refine ⟨a * d, b * (d + (p : ℤ) * c), hbd, ?_⟩
  push_cast
  field_simp [hbq, hdq, hden]

lemma not_two_add {p : ℕ} (hp : Nat.Prime p) (hodd : p ≠ 2) {u : ℚ} (hu : PadicDiv p 1 u) :
    -2 + u ≠ 0 := by
  intro h
  have hu2 : PadicDiv p 1 2 := by
    have : u = 2 := by linarith
    rwa [← this]
  rcases hu2 with ⟨a, b, hb, heq⟩
  have hbq : (b : ℚ) ≠ 0 := b_ne_zero hp hb
  have hZ : 2 * b = (p : ℤ) * a := by
    have h1 : (2 : ℚ) * (b : ℚ) = (p : ℚ) * (a : ℚ) := by
      have := (eq_div_iff hbq).mp heq
      simpa [pow_one] using this
    exact_mod_cast h1
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ 2 * b := ⟨a, hZ⟩
  rcases hpZ.dvd_mul.mp hdvd with h2 | hb'
  · have h2n : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) h2n
    have hge : 2 ≤ p := hp.two_le
    exact hodd (by omega)
  · exact hb hb'

lemma exact_congr {p r : ℕ} (hp : Nat.Prime p) {q₁ q₂ : ℚ}
    (hq₁ : PadicDiv p r q₁) (hnot : ¬PadicDiv p (r + 1) q₁)
    (hdiff : PadicDiv p (r + 1) (q₂ - q₁)) :
    PadicDiv p r q₂ ∧ ¬PadicDiv p (r + 1) q₂ := by
  have hq₂ : PadicDiv p r q₂ := by
    have : q₂ = q₁ + (q₂ - q₁) := by ring
    rw [this]
    exact hq₁.add hp (hdiff.mono (Nat.le_succ r))
  refine ⟨hq₂, fun h2 => hnot ?_⟩
  have : q₁ = q₂ - (q₂ - q₁) := by ring
  rw [this]
  exact h2.sub hp hdiff

lemma mul_nat_exact {p r m : ℕ} (hp : Nat.Prime p) (hm : ¬(p ∣ m)) {q : ℚ}
    (hq : PadicDiv p r q) (hnot : ¬PadicDiv p (r + 1) q) :
    PadicDiv p r ((m : ℚ) * q) ∧ ¬PadicDiv p (r + 1) ((m : ℚ) * q) := by
  refine ⟨by simpa using hq.mul_int hp (m : ℤ), ?_⟩
  rintro ⟨a, b, hb, heq⟩
  rcases hq with ⟨a0, b0, hb0, rfl⟩
  have hbq : (b : ℚ) ≠ 0 := b_ne_zero hp hb
  have hb0q : (b0 : ℚ) ≠ 0 := b_ne_zero hp hb0
  have hZ : (m : ℤ) * (p : ℤ) ^ r * a0 * b = (p : ℤ) ^ (r + 1) * a * b0 := by
    have hq' : (((m : ℤ) * (p : ℤ) ^ r * a0 * b : ℤ) : ℚ) =
        (((p : ℤ) ^ (r + 1) * a * b0 : ℤ) : ℚ) := by
      push_cast
      have h1 : (m : ℚ) * ((p : ℚ) ^ r * (a0 : ℚ) / (b0 : ℚ)) =
          (p : ℚ) ^ (r + 1) * (a : ℚ) / (b : ℚ) := heq
      field_simp [hbq, hb0q] at h1
      linarith
    exact Int.cast_injective hq'
  have hpr_ne : ((p : ℤ) ^ r) ≠ 0 := pow_ne_zero r (by exact_mod_cast hp.ne_zero)
  have hZ' : (m : ℤ) * a0 * b = (p : ℤ) * a * b0 := by
    have : (p : ℤ) ^ r * ((m : ℤ) * a0 * b) = (p : ℤ) ^ r * ((p : ℤ) * a * b0) := by
      rw [pow_succ] at hZ; linarith
    exact mul_left_cancel₀ hpr_ne this
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ (m : ℤ) * a0 * b := ⟨a * b0, by linarith⟩
  have hp_a0 : (p : ℤ) ∣ a0 := by
    rcases hpZ.dvd_mul.mp hdvd with hma | hbb
    · rcases hpZ.dvd_mul.mp hma with hmm | ha0
      · exact absurd (Int.natCast_dvd_natCast.mp hmm) hm
      · exact ha0
    · exact absurd hbb hb
  rcases hp_a0 with ⟨c, rfl⟩
  apply hnot
  refine ⟨c, b0, hb0, ?_⟩
  push_cast
  rw [pow_succ]
  ring

lemma mul_prime_exact {p r : ℕ} (hp : Nat.Prime p) {q : ℚ}
    (hq : PadicDiv p r q) (hnot : ¬PadicDiv p (r + 1) q) :
    PadicDiv p (r + 1) ((p : ℚ) * q) ∧ ¬PadicDiv p (r + 2) ((p : ℚ) * q) := by
  have h1 : PadicDiv p (r + 1) ((p : ℚ) * q) := by
    rcases hq with ⟨a, b, hb, rfl⟩
    refine ⟨a, b, hb, ?_⟩
    rw [pow_succ]; ring
  refine ⟨h1, ?_⟩
  rintro ⟨a, b, hb, heq⟩
  apply hnot
  refine ⟨a, b, hb, ?_⟩
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have : (p : ℚ) * q = (p : ℚ) * ((p : ℚ) ^ (r + 1) * (a : ℚ) / (b : ℚ)) := by
    rw [heq, pow_succ]; ring
  exact mul_left_cancel₀ hpq this

/-- Rational root of a monic integer cubic is $p$-integral ($p \nmid \text{den}$). -/
lemma monic_cubic_root_padic_int {p : ℕ} (hp : Nat.Prime p) {a2 a4 a6 : ℤ} {x : ℚ}
    (hx : x ^ 3 + (a2 : ℚ) * x ^ 2 + (a4 : ℚ) * x + (a6 : ℚ) = 0) :
    PadicDiv p 0 x := by
  have hden_ne : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hZ : x.num ^ 3 + a2 * x.num ^ 2 * (x.den : ℤ) + a4 * x.num * (x.den : ℤ) ^ 2
      + a6 * (x.den : ℤ) ^ 3 = 0 := by
    have hq : ((x.num ^ 3 + a2 * x.num ^ 2 * (x.den : ℤ) + a4 * x.num * (x.den : ℤ) ^ 2
        + a6 * (x.den : ℤ) ^ 3 : ℤ) : ℚ) = 0 := by
      push_cast
      set xd : ℚ := (x.den : ℚ)
      set xn : ℚ := (x.num : ℚ)
      have hx' : (xn / xd) ^ 3 + (a2 : ℚ) * (xn / xd) ^ 2 + (a4 : ℚ) * (xn / xd) + (a6 : ℚ) = 0 := by
        simpa [xn, xd, ← hx_eq] using hx
      have h1 := congrArg (· * xd ^ 3) hx'
      simp only [zero_mul] at h1
      field_simp [hden_ne] at h1
      linear_combination h1
    exact Int.cast_injective hq
  have hp_not_den : ¬((p : ℤ) ∣ (x.den : ℤ)) := by
    intro hpd
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hnum3 : (p : ℤ) ∣ x.num ^ 3 := by
      have : x.num ^ 3 = -(x.den : ℤ) * (a2 * x.num ^ 2 + a4 * x.num * (x.den : ℤ)
          + a6 * (x.den : ℤ) ^ 2) := by linarith
      rw [this]
      exact dvd_mul_of_dvd_left (dvd_neg.mpr hpd) _
    have hnum : (p : ℤ) ∣ x.num := hpZ.dvd_of_dvd_pow hnum3
    have hpn : p ∣ x.num.natAbs := Int.natCast_dvd.mp hnum
    have hpden : p ∣ x.den := Int.natCast_dvd_natCast.mp hpd
    have hcop : Nat.Coprime x.num.natAbs x.den := x.reduced
    have h1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hpn hpden
    exact Nat.not_dvd_of_pos_of_lt (by omega) hp.one_lt h1
  refine ⟨x.num, (x.den : ℤ), hp_not_den, ?_⟩
  simp only [pow_zero, one_mul, Int.cast_natCast]
  exact hx_eq

end PadicDiv

/-! ## Part 2: Formal-Group Torsion-Free Theorem on Integral Short Weierstrass Curves -/

/-- Integral short Weierstrass curve $y^2 = x^3 + a_2 x^2 + a_4 x + a_6$ over $\mathbb{Q}$. -/
def integralWeierstrass (a2 a4 a6 : ℤ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := (a2 : ℚ)
  a₃ := 0
  a₄ := (a4 : ℚ)
  a₆ := (a6 : ℚ)

/-- Local formal-group coordinate $t(P) = -x/y$ (with $t(\mathcal{O}) = 0$). -/
def tCoord {W : WeierstrassCurve ℚ} : W.toAffine.Point → ℚ
  | 0 => 0
  | .some x y _ => -x / y

/-- Membership in the $p$-adic formal-group kernel $E_r(\mathbb{Q}_p)$:
    either $P = \mathcal{O}$ or $P = (x, y)$ with $y \neq 0$, $t(P) \in p^r \mathbb{Z}_{(p)}$,
    and $w(P) = -1/y \in p^{3r} \mathbb{Z}_{(p)}$. -/
def InFormalKernel {W : WeierstrassCurve ℚ} (p r : ℕ) : W.toAffine.Point → Prop
  | 0 => True
  | .some x y _ => y ≠ 0 ∧ PadicDiv p r (-x / y) ∧ PadicDiv p (3 * r) (-1 / y)

private lemma short_curve_eq {a2 a4 a6 : ℤ} {x y : ℚ}
    (h : (integralWeierstrass a2 a4 a6).toAffine.Equation x y) :
    y ^ 2 = x ^ 3 + (a2 : ℚ) * x ^ 2 + (a4 : ℚ) * x + (a6 : ℚ) := by
  rw [WeierstrassCurve.Affine.equation_iff] at h
  simp only [integralWeierstrass, WeierstrassCurve.toAffine, zero_mul, add_zero] at h
  exact h

private lemma short_tw_eq {a2 a4 a6 : ℤ} {x y : ℚ} (hy : y ≠ 0)
    (h : (integralWeierstrass a2 a4 a6).toAffine.Equation x y) :
    let t := -x / y
    let w := -1 / y
    w = t ^ 3 + (a2 : ℚ) * t ^ 2 * w + (a4 : ℚ) * t * w ^ 2 + (a6 : ℚ) * w ^ 3 := by
  have heq := short_curve_eq h
  dsimp only
  field_simp [hy]
  linear_combination -heq

private lemma formal_kernel_x_not_padic_int {a2 a4 a6 : ℤ} {p r : ℕ}
    (hp : Nat.Prime p) (hr : 1 ≤ r) {x y : ℚ}
    (heq : (integralWeierstrass a2 a4 a6).toAffine.Equation x y)
    (hy : y ≠ 0) (hw : PadicDiv p (3 * r) (-1 / y)) :
    ¬PadicDiv p 0 x := by
  intro hx
  have hcur := short_curve_eq heq
  have hy2 : PadicDiv p 0 (y ^ 2) := by
    rw [hcur]
    have hx2 : PadicDiv p 0 (x ^ 2) := by simpa using hx.pow hp 2
    have hx3 : PadicDiv p 0 (x ^ 3) := by simpa using hx.pow hp 3
    exact ((hx3.add hp (hx2.mul_int hp a2)).add hp (hx.mul_int hp a4)).add hp (PadicDiv.of_int p hp a6)
  have hw1 : PadicDiv p 1 (-1 / y) := hw.mono (by omega)
  have hw2 : PadicDiv p 2 ((-1 / y) ^ 2) := by simpa using hw1.pow hp 2
  have h1 : PadicDiv p 2 (y ^ 2 * (-1 / y) ^ 2) := by simpa using hy2.mul hp hw2
  have hmul : y ^ 2 * (-1 / y) ^ 2 = 1 := by field_simp [hy]
  rw [hmul] at h1
  exact PadicDiv.not_one hp (by omega) h1

private lemma formal_kernel_t_ne_zero {a2 a4 a6 : ℤ} {p r : ℕ}
    (hp : Nat.Prime p) (hr : 1 ≤ r) {x y : ℚ}
    (heq : (integralWeierstrass a2 a4 a6).toAffine.Equation x y)
    (hy : y ≠ 0) (hw : PadicDiv p (3 * r) (-1 / y)) :
    -x / y ≠ 0 := by
  intro ht0
  have hx0 : x = 0 := by
    rcases div_eq_zero_iff.mp ht0 with h | h
    · linarith
    · exact absurd h hy
  exact formal_kernel_x_not_padic_int hp hr heq hy hw (hx0 ▸ PadicDiv.zero p 0 hp)

/-- Exact cubic factorization along the secant/tangent line on a short Weierstrass curve:
    `x^3 + a2*x^2 + a4*x + a6 - (lam*x + μ)^2 = (x - x₁)*(x - x₂)*(x - x₃)` for all `x : ℚ`. -/
private lemma short_line_cubic_factor {a2 a4 a6 : ℤ} {x₁ y₁ x₂ y₂ : ℚ}
    (h₁ : (integralWeierstrass a2 a4 a6).toAffine.Equation x₁ y₁)
    (h₂ : (integralWeierstrass a2 a4 a6).toAffine.Equation x₂ y₂)
    (hinv : ¬(x₁ = x₂ ∧ y₁ = (integralWeierstrass a2 a4 a6).toAffine.negY x₂ y₂)) :
    let W := integralWeierstrass a2 a4 a6
    let lam := W.toAffine.slope x₁ x₂ y₁ y₂
    let μ := y₁ - lam * x₁
    let x₃ := W.toAffine.addX x₁ x₂ lam
    ∀ x : ℚ,
      x ^ 3 + (a2 : ℚ) * x ^ 2 + (a4 : ℚ) * x + (a6 : ℚ) - (lam * x + μ) ^ 2 =
        (x - x₁) * (x - x₂) * (x - x₃) := by
  intro W lam μ x₃ x
  have hc1 := short_curve_eq h₁
  have hc2 := short_curve_eq h₂
  have hnegY2 : W.toAffine.negY x₂ y₂ = -y₂ := by
    simp [WeierstrassCurve.Affine.negY, W, integralWeierstrass]
  have hx₃_def : x₃ = lam ^ 2 - (a2 : ℚ) - x₁ - x₂ := by
    dsimp [x₃, W, integralWeierstrass, WeierstrassCurve.Affine.addX]; ring
  rw [hx₃_def]
  dsimp [μ]
  by_cases hx : x₁ = x₂
  · have hy_eq : y₁ = y₂ := by
      have hsq : y₁ ^ 2 = y₂ ^ 2 := by rw [hc1, hc2, hx]
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (fun h => hinv ⟨hx, by rw [hnegY2]; exact h⟩)
    have hy1_ne : y₁ ≠ 0 := by
      intro hy0; apply hinv; refine ⟨hx, ?_⟩; rw [hnegY2, ← hy_eq, hy0]; ring
    have hlam : 2 * y₁ * lam = 3 * x₁ ^ 2 + 2 * (a2 : ℚ) * x₁ + (a4 : ℚ) := by
      dsimp [lam]
      rw [WeierstrassCurve.Affine.slope_of_Y_ne hx (fun h => hinv ⟨hx, h⟩)]
      simp only [integralWeierstrass, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY,
        hy_eq, zero_mul, sub_zero]
      have hy2_ne : y₂ ≠ 0 := hy_eq ▸ hy1_ne
      field_simp [hy2_ne]
      ring
    subst hx
    linear_combination -hc1 - (x - x₁) * hlam
  · have hdx : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    have hlam : lam = (y₂ - y₁) / (x₂ - x₁) := by
      dsimp [lam]
      rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
      field_simp [sub_ne_zero.mpr hx, hdx]; ring
    rw [hlam]
    field_simp [hdx]
    linear_combination (x - x₂) * (x₂ - x₁) * hc1 - (x - x₁) * (x₂ - x₁) * hc2

/-- Helper: formal-group Vieta identity extracting `t₃ - (t₁ + t₂) = c₂ / c₃` from the
    secant/tangent cubic factorization on any integral short Weierstrass curve. -/
private lemma formal_kernel_vieta_diff {a2 a4 a6 : ℤ} {x₁ y₁ x₂ y₂ x₃ y₃ α β lam : ℚ}
    (h₁ : (integralWeierstrass a2 a4 a6).toAffine.Equation x₁ y₁)
    (h₂ : (integralWeierstrass a2 a4 a6).toAffine.Equation x₂ y₂)
    (hinv : ¬(x₁ = x₂ ∧ y₁ = (integralWeierstrass a2 a4 a6).toAffine.negY x₂ y₂))
    (hlam_def : lam = (integralWeierstrass a2 a4 a6).toAffine.slope x₁ x₂ y₁ y₂)
    (hx₃_def : x₃ = (integralWeierstrass a2 a4 a6).toAffine.addX x₁ x₂ lam)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃_ne : y₃ ≠ 0) (hβ_ne0 : β ≠ 0)
    (hlam_fg : lam = α / β) (hμ_fg : y₁ - lam * x₁ = -1 / β)
    (hμ_rel : β * y₁ = α * x₁ - 1) (hby₂ : β * y₂ = α * x₂ - 1) (hby₃ : β * y₃ = 1 - α * x₃)
    (hc₃_ne : 1 + (a2 : ℚ) * α + (a4 : ℚ) * α ^ 2 + (a6 : ℚ) * α ^ 3 ≠ 0) :
    -x₃ / y₃ - (-x₁ / y₁ + -x₂ / y₂) =
      ((a2 : ℚ) * β + 2 * (a4 : ℚ) * α * β + 3 * (a6 : ℚ) * α ^ 2 * β) /
      (1 + (a2 : ℚ) * α + (a4 : ℚ) * α ^ 2 + (a6 : ℚ) * α ^ 3) := by
  set t₁ : ℚ := -x₁ / y₁
  set t₂ : ℚ := -x₂ / y₂
  set t₃ : ℚ := -x₃ / y₃
  set c₃ : ℚ := 1 + (a2 : ℚ) * α + (a4 : ℚ) * α ^ 2 + (a6 : ℚ) * α ^ 3
  set c₂ : ℚ := (a2 : ℚ) * β + 2 * (a4 : ℚ) * α * β + 3 * (a6 : ℚ) * α ^ 2 * β
  have hpoly_eq : ∀ t : ℚ, α * t + β ≠ 0 →
      t ^ 3 + (a2 : ℚ) * t ^ 2 * (α * t + β) + (a4 : ℚ) * t * (α * t + β) ^ 2
        + (a6 : ℚ) * (α * t + β) ^ 3 - (α * t + β) =
      β ^ 3 * y₁ * y₂ * y₃ * (t - t₁) * (t - t₂) * (t + t₃) := by
    intro t hden_t
    have hfac := short_line_cubic_factor h₁ h₂ hinv (t / (α * t + β))
    rw [← hlam_def, ← hx₃_def] at hfac
    have hmul := congrArg (· * (α * t + β) ^ 3) hfac
    have hlhs : ((t / (α * t + β)) ^ 3 + (a2 : ℚ) * (t / (α * t + β)) ^ 2
        + (a4 : ℚ) * (t / (α * t + β)) + (a6 : ℚ)
        - (lam * (t / (α * t + β)) + (y₁ - lam * x₁)) ^ 2) * (α * t + β) ^ 3 =
        t ^ 3 + (a2 : ℚ) * t ^ 2 * (α * t + β) + (a4 : ℚ) * t * (α * t + β) ^ 2
          + (a6 : ℚ) * (α * t + β) ^ 3 - (α * t + β) := by
      have hline : lam * (t / (α * t + β)) + (y₁ - lam * x₁) = -1 / (α * t + β) := by
        rw [hμ_fg, hlam_fg]
        have h1 : (α / β) * (t / (α * t + β)) + -1 / β = (α * t - (α * t + β)) / (β * (α * t + β)) := by
          field_simp [hden_t, hβ_ne0]; ring
        rw [h1]
        have h2 : α * t - (α * t + β) = -β := by ring
        rw [h2]
        field_simp [hden_t, hβ_ne0]
      rw [hline]
      generalize hD : α * t + β = D at hden_t ⊢
      field_simp [hden_t]
    have hrhs : ((t / (α * t + β) - x₁) * (t / (α * t + β) - x₂) * (t / (α * t + β) - x₃))
        * (α * t + β) ^ 3 =
        β ^ 3 * y₁ * y₂ * y₃ * (t - t₁) * (t - t₂) * (t + t₃) := by
      have hf1 : (t / (α * t + β) - x₁) * (α * t + β) = -(β * y₁) * (t - t₁) := by
        rw [sub_mul, div_mul_cancel₀ _ hden_t]
        have hr : -(β * y₁) * (t - t₁) = -(β * y₁) * t - β * x₁ := by
          dsimp [t₁]; field_simp [hy₁]; ring
        rw [hr]; linear_combination t * hμ_rel
      have hf2 : (t / (α * t + β) - x₂) * (α * t + β) = -(β * y₂) * (t - t₂) := by
        rw [sub_mul, div_mul_cancel₀ _ hden_t]
        have hr : -(β * y₂) * (t - t₂) = -(β * y₂) * t - β * x₂ := by
          dsimp [t₂]; field_simp [hy₂]; ring
        rw [hr]; linear_combination t * hby₂
      have hf3 : (t / (α * t + β) - x₃) * (α * t + β) = (β * y₃) * (t + t₃) := by
        rw [sub_mul, div_mul_cancel₀ _ hden_t]
        have hr : (β * y₃) * (t + t₃) = (β * y₃) * t - β * x₃ := by
          dsimp [t₃]; field_simp [hy₃_ne]; ring
        rw [hr]; linear_combination -t * hby₃
      calc ((t / (α * t + β) - x₁) * (t / (α * t + β) - x₂) * (t / (α * t + β) - x₃)) * (α * t + β) ^ 3
          = ((t / (α * t + β) - x₁) * (α * t + β)) * ((t / (α * t + β) - x₂) * (α * t + β))
              * ((t / (α * t + β) - x₃) * (α * t + β)) := by ring
        _ = (-(β * y₁) * (t - t₁)) * (-(β * y₂) * (t - t₂)) * ((β * y₃) * (t + t₃)) := by
              rw [hf1, hf2, hf3]
        _ = β ^ 3 * y₁ * y₂ * y₃ * (t - t₁) * (t - t₂) * (t + t₃) := by ring
    rw [hlhs, hrhs] at hmul
    exact hmul
  set K : ℚ := β ^ 3 * y₁ * y₂ * y₃
  set A3 : ℚ := c₃ - K
  set A2 : ℚ := c₂ - K * (t₃ - t₁ - t₂)
  set A1 : ℚ := (a4 : ℚ) * β ^ 2 + 3 * (a6 : ℚ) * α * β ^ 2 - α
      - K * (t₁ * t₂ - (t₁ + t₂) * t₃)
  set A0 : ℚ := (a6 : ℚ) * β ^ 3 - β - K * (t₁ * t₂ * t₃)
  have hD : ∀ t : ℚ, α * t + β ≠ 0 → A3 * t ^ 3 + A2 * t ^ 2 + A1 * t + A0 = 0 := by
    intro t ht
    have h1 := hpoly_eq t ht
    dsimp [A3, A2, A1, A0, K, c₃, c₂]
    linear_combination h1
  set s : ℚ := if α = 0 then 0 else -β / α + 1
  have hs : ∀ k : ℕ, α * (s + (k : ℚ)) + β ≠ 0 := by
    intro k
    by_cases hα0 : α = 0
    · simp [s, hα0, hβ_ne0]
    · simp only [s, ite_eq_right_iff.mpr (fun h => absurd h hα0)]
      have hk : (1 : ℚ) + (k : ℚ) ≠ 0 := by positivity
      have : α * (-β / α + 1 + (k : ℚ)) + β = α * (1 + (k : ℚ)) := by
        field_simp [hα0]; ring
      rw [this]
      exact mul_ne_zero hα0 hk
  have e0 := hD (s + 0) (by simpa using hs 0)
  have e1 := hD (s + 1) (by simpa using hs 1)
  have e2 := hD (s + 2) (by simpa using hs 2)
  have e3 := hD (s + 3) (by simpa using hs 3)
  have hA3 : A3 = 0 := by linarith [e0, e1, e2, e3]
  have hA2 : A2 = 0 := by
    have h2d : 2 * A2 + 6 * (s + 1) * A3 = 0 := by linarith [e0, e1, e2]
    rw [hA3] at h2d; linarith
  have hK_eq : K = c₃ := by dsimp [A3] at hA3; linarith
  have hc2_eq : c₂ = c₃ * (t₃ - t₁ - t₂) := by
    dsimp [A2] at hA2; rw [hK_eq] at hA2; linarith
  rw [eq_div_iff hc₃_ne]
  linarith

/-- Helper: in the doubling case (`x₁ = x₂`, `y₁ = y₂`) inside the formal-group kernel
    at an odd prime `p`, the line intercept `β = w₁ - α * t₁` is nonzero. -/
private lemma formal_kernel_doubling_beta_ne_zero {a2 a4 a6 : ℤ} {p r : ℕ}
    (hp : Nat.Prime p) (hodd : p ≠ 2) (hr : 1 ≤ r)
    {x₁ y₁ : ℚ} (h₁ : (integralWeierstrass a2 a4 a6).toAffine.Equation x₁ y₁)
    (hy₁ : y₁ ≠ 0) (ht₁ : PadicDiv p r (-x₁ / y₁)) (hw₁ : PadicDiv p (3 * r) (-1 / y₁)) :
    let t₁ : ℚ := -x₁ / y₁
    let w₁ : ℚ := -1 / y₁
    let den_fg : ℚ := 1 - (a2 : ℚ) * t₁ ^ 2 - (a4 : ℚ) * t₁ * (w₁ + w₁)
        - (a6 : ℚ) * (w₁ ^ 2 + w₁ * w₁ + w₁ ^ 2)
    let num_fg : ℚ := t₁ ^ 2 + t₁ * t₁ + t₁ ^ 2 + (a2 : ℚ) * (t₁ + t₁) * w₁ + (a4 : ℚ) * w₁ ^ 2
    w₁ * den_fg - t₁ * num_fg ≠ 0 := by
  intro t₁ w₁ den_fg num_fg hprod0
  have htw1 : w₁ = t₁ ^ 3 + (a2 : ℚ) * t₁ ^ 2 * w₁ + (a4 : ℚ) * t₁ * w₁ ^ 2 + (a6 : ℚ) * w₁ ^ 3 :=
    short_tw_eq hy₁ h₁
  set uw : ℚ := 1 - (a2 : ℚ) * t₁ ^ 2 - (a4 : ℚ) * t₁ * w₁ - (a6 : ℚ) * w₁ ^ 2
  have huw_sub : PadicDiv p 1 (uw - 1) := by
    have hA : PadicDiv p 1 ((a2 : ℚ) * t₁ ^ 2) := ((ht₁.pow hp 2).mul_int hp a2).mono (by omega)
    have hB : PadicDiv p 1 ((a4 : ℚ) * t₁ * w₁) := by
      have := ((ht₁.mul hp hw₁).mul_int hp a4).mono (by omega : 1 ≤ r + 3 * r)
      simpa [mul_assoc] using this
    have hC : PadicDiv p 1 ((a6 : ℚ) * w₁ ^ 2) := ((hw₁.pow hp 2).mul_int hp a6).mono (by omega)
    have : uw - 1 = -((a2 : ℚ) * t₁ ^ 2 + (a4 : ℚ) * t₁ * w₁ + (a6 : ℚ) * w₁ ^ 2) := by
      dsimp [uw]; ring
    rw [this]; exact ((hA.add hp hB).add hp hC).neg
  have huw_ne : uw ≠ 0 := by
    have := PadicDiv.one_add_ne_zero hp huw_sub; simpa [add_sub_cancel] using this
  have hw1_t1 : w₁ = t₁ ^ 3 / uw := by
    rw [eq_div_iff huw_ne]; dsimp [uw]; linear_combination htw1
  have hquot : w₁ * den_fg - t₁ * num_fg =
      t₁ ^ 3 * (-2 + (-(a2 : ℚ) * t₁ ^ 2 - 2 * (a4 : ℚ) * t₁ * w₁ - 3 * (a6 : ℚ) * w₁ ^ 2
        + (1 / uw - 1) * (1 - (a2 : ℚ) * t₁ ^ 2 - 2 * (a4 : ℚ) * t₁ * w₁ - 3 * (a6 : ℚ) * w₁ ^ 2)
        - (2 * (a2 : ℚ) * t₁ + (a4 : ℚ) * w₁) * (t₁ / uw))) := by
    dsimp [den_fg, num_fg]
    have h1 : w₁ * (1 - (a2 : ℚ) * t₁ ^ 2 - (a4 : ℚ) * t₁ * (w₁ + w₁) - (a6 : ℚ) * (w₁ ^ 2 + w₁ * w₁ + w₁ ^ 2))
        - t₁ * (t₁ ^ 2 + t₁ * t₁ + t₁ ^ 2 + (a2 : ℚ) * (t₁ + t₁) * w₁ + (a4 : ℚ) * w₁ ^ 2)
        = w₁ * (1 - (a2 : ℚ) * t₁ ^ 2 - 2 * (a4 : ℚ) * t₁ * w₁ - 3 * (a6 : ℚ) * w₁ ^ 2)
        - 3 * t₁ ^ 3 - (2 * (a2 : ℚ) * t₁ + (a4 : ℚ) * w₁) * t₁ * w₁ := by ring
    rw [h1, hw1_t1]
    field_simp [huw_ne]
    ring
  have ht1_ne : t₁ ≠ 0 := formal_kernel_t_ne_zero hp hr h₁ hy₁ hw₁
  have hfac0 : -2 + (-(a2 : ℚ) * t₁ ^ 2 - 2 * (a4 : ℚ) * t₁ * w₁ - 3 * (a6 : ℚ) * w₁ ^ 2
        + (1 / uw - 1) * (1 - (a2 : ℚ) * t₁ ^ 2 - 2 * (a4 : ℚ) * t₁ * w₁ - 3 * (a6 : ℚ) * w₁ ^ 2)
        - (2 * (a2 : ℚ) * t₁ + (a4 : ℚ) * w₁) * (t₁ / uw)) = 0 := by
    rw [hquot] at hprod0
    exact (mul_eq_zero.mp hprod0).resolve_left (pow_ne_zero 3 ht1_ne)
  have hu_big : PadicDiv p 1 (-(a2 : ℚ) * t₁ ^ 2 - 2 * (a4 : ℚ) * t₁ * w₁ - 3 * (a6 : ℚ) * w₁ ^ 2
        + (1 / uw - 1) * (1 - (a2 : ℚ) * t₁ ^ 2 - 2 * (a4 : ℚ) * t₁ * w₁ - 3 * (a6 : ℚ) * w₁ ^ 2)
        - (2 * (a2 : ℚ) * t₁ + (a4 : ℚ) * w₁) * (t₁ / uw)) := by
    have hA : PadicDiv p 1 (-(a2 : ℚ) * t₁ ^ 2) := by
      simpa [neg_mul] using ((ht₁.pow hp 2).mul_int hp a2).neg.mono (by omega)
    have hB : PadicDiv p 1 (2 * (a4 : ℚ) * t₁ * w₁) := by
      have := ((ht₁.mul hp hw₁).mul_int hp (2 * a4)).mono (by omega : 1 ≤ r + 3 * r)
      push_cast at this; simpa [mul_assoc] using this
    have hC : PadicDiv p 1 (3 * (a6 : ℚ) * w₁ ^ 2) := by
      have := ((hw₁.pow hp 2).mul_int hp (3 * a6)).mono (by omega : 1 ≤ 2 * (3 * r))
      push_cast at this; simpa [mul_assoc] using this
    have h1uw : PadicDiv p 1 (1 / uw - 1) := by
      have : 1 / uw - 1 = -(uw - 1) / (1 + (uw - 1)) := by field_simp [huw_ne]; ring
      rw [this]; exact huw_sub.neg.div_one_add hp huw_sub
    have hpart1 : PadicDiv p 0 (1 - (a2 : ℚ) * t₁ ^ 2 - 2 * (a4 : ℚ) * t₁ * w₁ - 3 * (a6 : ℚ) * w₁ ^ 2) := by
      have h0 := PadicDiv.of_int p hp 1
      have h1' := ((ht₁.pow hp 2).mul_int hp a2).mono (by omega : 0 ≤ 2 * r)
      have h2' := hB.mono (by omega : 0 ≤ 1)
      have h3' := hC.mono (by omega : 0 ≤ 1)
      exact ((h0.sub hp h1').sub hp h2').sub hp h3'
    have hpart2 : PadicDiv p 1 ((1 / uw - 1) * (1 - (a2 : ℚ) * t₁ ^ 2 - 2 * (a4 : ℚ) * t₁ * w₁ - 3 * (a6 : ℚ) * w₁ ^ 2)) := by
      simpa using h1uw.mul hp hpart1
    have htuw : PadicDiv p 1 (t₁ / uw) := by
      have : uw = 1 + (uw - 1) := by ring
      rw [this]; exact (ht₁.mono hr).div_one_add hp huw_sub
    have hpart3 : PadicDiv p 1 ((2 * (a2 : ℚ) * t₁ + (a4 : ℚ) * w₁) * (t₁ / uw)) := by
      have hlin : PadicDiv p 0 (2 * (a2 : ℚ) * t₁ + (a4 : ℚ) * w₁) := by
        have h2a : PadicDiv p 0 (2 * (a2 : ℚ) * t₁) := by
          have := (ht₁.mul_int hp (2 * a2)).mono (by omega : 0 ≤ r)
          push_cast at this; simpa [mul_assoc] using this
        have ha4 := (hw₁.mul_int hp a4).mono (by omega : 0 ≤ 3 * r)
        exact h2a.add hp ha4
      simpa using hlin.mul hp htuw
    exact (((hA.sub hp hB).sub hp hC).add hp hpart2).sub hp hpart3
  exact PadicDiv.not_two_add hp hodd hu_big hfac0

set_option maxHeartbeats 800000 in
/-- Core closure and congruence theorem for the $p$-adic formal-group kernel $E_r(\mathbb{Q}_p)$
    on any integral short Weierstrass curve $y^2 = x^3 + a_2 x^2 + a_4 x + a_6$ at any odd prime $p$. -/
theorem formal_kernel_add {a2 a4 a6 : ℤ} {p r : ℕ}
    (hp : Nat.Prime p) (hodd : p ≠ 2) (hr : 1 ≤ r)
    {P₁ P₂ : (integralWeierstrass a2 a4 a6).toAffine.Point}
    (hP₁ : InFormalKernel p r P₁) (hP₂ : InFormalKernel p r P₂) :
    InFormalKernel p r (P₁ + P₂) ∧
    PadicDiv p (3 * r) (tCoord (P₁ + P₂) - (tCoord P₁ + tCoord P₂)) := by
  cases P₁ with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add]
    refine ⟨hP₂, ?_⟩
    simp only [tCoord, zero_add, sub_self]
    exact PadicDiv.zero p (3 * r) hp
  | some x₁ y₁ h₁ =>
    cases P₂ with
    | zero =>
      rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero]
      refine ⟨hP₁, ?_⟩
      simp only [tCoord, add_zero, sub_self]
      exact PadicDiv.zero p (3 * r) hp
    | some x₂ y₂ h₂ =>
      let W := integralWeierstrass a2 a4 a6
      rcases hP₁ with ⟨hy₁, ht₁, hw₁⟩
      rcases hP₂ with ⟨hy₂, ht₂, hw₂⟩
      have hnegY2 : W.toAffine.negY x₂ y₂ = -y₂ := by
        simp [WeierstrassCurve.Affine.negY, W, integralWeierstrass]
      by_cases hinv : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
      · have hadd0 : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
            WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ = 0 :=
          WeierstrassCurve.Affine.Point.add_of_Y_eq hinv.1 hinv.2
        rw [hadd0]
        refine ⟨trivial, ?_⟩
        simp only [tCoord, hinv.1, hinv.2, hnegY2]
        have hzero : 0 - (-x₂ / -y₂ + -x₂ / y₂) = 0 := by field_simp [hy₂]; ring
        rw [hzero]
        exact PadicDiv.zero p (3 * r) hp
      · have hadd := WeierstrassCurve.Affine.Point.add_some (h₁ := h₁) (h₂ := h₂) hinv
        rw [hadd]
        set t₁ : ℚ := -x₁ / y₁
        set w₁ : ℚ := -1 / y₁
        set t₂ : ℚ := -x₂ / y₂
        set w₂ : ℚ := -1 / y₂
        have htw1 : w₁ = t₁ ^ 3 + (a2 : ℚ) * t₁ ^ 2 * w₁ + (a4 : ℚ) * t₁ * w₁ ^ 2 + (a6 : ℚ) * w₁ ^ 3 :=
          short_tw_eq hy₁ h₁.1
        have htw2 : w₂ = t₂ ^ 3 + (a2 : ℚ) * t₂ ^ 2 * w₂ + (a4 : ℚ) * t₂ * w₂ ^ 2 + (a6 : ℚ) * w₂ ^ 3 :=
          short_tw_eq hy₂ h₂.1
        let lam : ℚ := W.toAffine.slope x₁ x₂ y₁ y₂
        let x₃ : ℚ := W.toAffine.addX x₁ x₂ lam
        let y₃ : ℚ := W.toAffine.addY x₁ x₂ y₁ lam
        let den_fg : ℚ := 1 - (a2 : ℚ) * t₂ ^ 2 - (a4 : ℚ) * t₂ * (w₁ + w₂)
            - (a6 : ℚ) * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)
        let num_fg : ℚ := t₂ ^ 2 + t₂ * t₁ + t₁ ^ 2 + (a2 : ℚ) * (t₂ + t₁) * w₁ + (a4 : ℚ) * w₁ ^ 2
        have hnum_fg : PadicDiv p (2 * r) num_fg := by
          have ht1_2 : PadicDiv p (2 * r) (t₁ ^ 2) := by simpa [two_mul] using ht₁.pow hp 2
          have ht2_2 : PadicDiv p (2 * r) (t₂ ^ 2) := by simpa [two_mul] using ht₂.pow hp 2
          have ht12 : PadicDiv p (2 * r) (t₂ * t₁) := by simpa [two_mul] using ht₂.mul hp ht₁
          have htw_term : PadicDiv p (2 * r) ((a2 : ℚ) * (t₂ + t₁) * w₁) := by
            have h1 : PadicDiv p (r + 3 * r) ((t₂ + t₁) * w₁) := (ht₂.add hp ht₁).mul hp hw₁
            have h2 := (h1.mul_int hp a2).mono (by omega : 2 * r ≤ r + 3 * r)
            simpa [mul_assoc] using h2
          have hw1_2 : PadicDiv p (2 * r) ((a4 : ℚ) * w₁ ^ 2) := by
            have h1 : PadicDiv p (2 * (3 * r)) (w₁ ^ 2) := hw₁.pow hp 2
            exact (h1.mul_int hp a4).mono (by omega)
          exact (((ht2_2.add hp ht12).add hp ht1_2).add hp htw_term).add hp hw1_2
        have hu_den : PadicDiv p 1 (den_fg - 1) := by
          have hsub : den_fg - 1 = -((a2 : ℚ) * t₂ ^ 2 + (a4 : ℚ) * t₂ * (w₁ + w₂)
              + (a6 : ℚ) * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) := by dsimp [den_fg]; ring
          rw [hsub]
          have hA : PadicDiv p 1 ((a2 : ℚ) * t₂ ^ 2) := ((ht₂.pow hp 2).mul_int hp a2).mono (by omega)
          have hB : PadicDiv p 1 ((a4 : ℚ) * t₂ * (w₁ + w₂)) := by
            have := ((ht₂.mul hp (hw₁.add hp hw₂)).mul_int hp a4).mono (by omega : 1 ≤ r + 3 * r)
            simpa [mul_assoc] using this
          have hC : PadicDiv p 1 ((a6 : ℚ) * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) := by
            have h1 : PadicDiv p (6 * r) (w₁ ^ 2) := by
              have := hw₁.pow hp 2; rwa [show 2 * (3 * r) = 6 * r by omega] at this
            have h2 : PadicDiv p (6 * r) (w₁ * w₂) := by
              have := hw₁.mul hp hw₂; rwa [show 3 * r + 3 * r = 6 * r by omega] at this
            have h3 : PadicDiv p (6 * r) (w₂ ^ 2) := by
              have := hw₂.pow hp 2; rwa [show 2 * (3 * r) = 6 * r by omega] at this
            exact (((h1.add hp h2).add hp h3).mul_int hp a6).mono (by omega)
          exact ((hA.add hp hB).add hp hC).neg
        have hden_ne : den_fg ≠ 0 := by
          have := PadicDiv.one_add_ne_zero hp hu_den
          simpa [add_sub_cancel] using this
        let α : ℚ := num_fg / den_fg
        let β : ℚ := w₁ - α * t₁
        have hα : PadicDiv p (2 * r) α := by
          have : den_fg = 1 + (den_fg - 1) := by ring
          dsimp [α]; rw [this]
          exact hnum_fg.div_one_add hp hu_den
        have hβ : PadicDiv p (3 * r) β := by
          have hαt : PadicDiv p (3 * r) (α * t₁) := by
            have := hα.mul hp ht₁
            rwa [show 2 * r + r = 3 * r by omega] at this
          exact hw₁.sub hp hαt
        have hμ_rel : β * y₁ = α * x₁ - 1 := by
          dsimp [β, t₁, w₁]; field_simp [hy₁]; ring
        have hdiff_tw : (w₂ - w₁) * den_fg = (t₂ - t₁) * num_fg := by
          dsimp [den_fg, num_fg]
          linear_combination htw2 - htw1
        -- Prove β ≠ 0, lam = α / β, y₁ - lam * x₁ = -1 / β, and β * y₂ = α * x₂ - 1!
        have hβ_rel : β ≠ 0 ∧ lam = α / β ∧ y₁ - lam * x₁ = -1 / β ∧ β * y₂ = α * x₂ - 1 := by
          by_cases hx : x₁ = x₂
          · have hy_eq : y₁ = y₂ := by
              have hsq : y₁ ^ 2 = y₂ ^ 2 := by rw [short_curve_eq h₁.1, short_curve_eq h₂.1, hx]
              exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (fun h => hinv ⟨hx, by rw [hnegY2]; exact h⟩)
            have ht_eq : t₂ = t₁ := by dsimp [t₁, t₂]; rw [hx, hy_eq]
            have hw_eq : w₂ = w₁ := by dsimp [w₁, w₂]; rw [hy_eq]
            have hlam_eq : lam = (3 * x₁ ^ 2 + 2 * (a2 : ℚ) * x₁ + (a4 : ℚ)) / (2 * y₁) := by
              dsimp [lam]
              rw [WeierstrassCurve.Affine.slope_of_Y_ne hx (fun h => hinv ⟨hx, h⟩)]
              simp [W, integralWeierstrass, WeierstrassCurve.Affine.negY, hy_eq]; ring
            have hβ_ne0 : β ≠ 0 := by
              intro hβ0
              have hprod0 : w₁ * den_fg - t₁ * num_fg = 0 := by
                have : β * den_fg = w₁ * den_fg - t₁ * num_fg := by
                  dsimp [β, α]; field_simp [hden_ne]
                rw [hβ0, zero_mul] at this; exact this.symm
              dsimp [den_fg, num_fg] at hprod0
              rw [ht_eq, hw_eq] at hprod0
              exact formal_kernel_doubling_beta_ne_zero hp hodd hr h₁.1 hy₁ ht₁ hw₁ hprod0
            have hlam_fg : lam = α / β := by
              have hcur1 := short_curve_eq h₁.1
              rw [hlam_eq]
              have hnum_eq : (3 * x₁ ^ 2 + 2 * (a2 : ℚ) * x₁ + (a4 : ℚ)) * (w₁ * den_fg - t₁ * num_fg)
                  = 2 * y₁ * num_fg := by
                dsimp [den_fg, num_fg]
                rw [ht_eq, hw_eq]
                dsimp [t₁, w₁]
                field_simp [hy₁]
                linear_combination -3 * (3 * x₁ ^ 2 + 2 * (a2 : ℚ) * x₁ + (a4 : ℚ)) * hcur1
              have hβ_den : β * den_fg = w₁ * den_fg - t₁ * num_fg := by
                dsimp [β, α]; field_simp [hden_ne]
              rw [← hβ_den] at hnum_eq
              dsimp [α]
              field_simp [hy₁, hden_ne, hβ_ne0]
              linear_combination hnum_eq
            have hμ_fg : y₁ - lam * x₁ = -1 / β := by
              rw [hlam_fg]; field_simp [hβ_ne0]; linear_combination hμ_rel
            refine ⟨hβ_ne0, hlam_fg, hμ_fg, ?_⟩
            rw [← hx, ← hy_eq]; exact hμ_rel
          · have ht_ne : t₂ ≠ t₁ := by
              intro hteq
              have h0 : (w₂ - w₁) * den_fg = 0 := by rw [hdiff_tw, hteq, sub_self, zero_mul]
              have hw_eq : w₂ = w₁ := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hden_ne)
              have hy_eq : y₁ = y₂ := by
                dsimp [w₁, w₂] at hw_eq; field_simp [hy₁, hy₂] at hw_eq; linarith
              have hx_eq : x₁ = x₂ := by
                dsimp [t₁, t₂] at hteq; rw [hy_eq] at hteq; field_simp [hy₂] at hteq; linarith
              exact hx hx_eq
            have hdet : y₂ * x₁ - y₁ * x₂ ≠ 0 := by
              intro h0
              apply ht_ne
              dsimp [t₁, t₂]
              field_simp [hy₁, hy₂]
              linarith
            have hα_eq : α = (w₂ - w₁) / (t₂ - t₁) := by
              dsimp [α]
              rw [eq_div_iff (sub_ne_zero.mpr ht_ne), div_mul_eq_mul_div, div_eq_iff hden_ne]
              linear_combination -hdiff_tw
            have hβ_eq : β = (x₂ - x₁) / (y₁ * y₂ * (t₂ - t₁)) := by
              have ht_sub : t₂ - t₁ = (y₂ * x₁ - y₁ * x₂) / (y₁ * y₂) := by
                dsimp [t₁, t₂]; field_simp [hy₁, hy₂]; ring
              dsimp [β]
              rw [hα_eq, ht_sub]
              dsimp [t₁, w₁, t₂, w₂]
              field_simp [hy₁, hy₂, hdet]
              ring
            have hβ_ne0 : β ≠ 0 := by
              rw [hβ_eq]
              exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hx))
                (mul_ne_zero (mul_ne_zero hy₁ hy₂) (sub_ne_zero.mpr ht_ne))
            have hlam_eq : lam = (y₂ - y₁) / (x₂ - x₁) := by
              dsimp [lam]
              rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
              field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr (Ne.symm hx)]; ring
            have hlam_fg : lam = α / β := by
              have ht_sub : t₂ - t₁ = (y₂ * x₁ - y₁ * x₂) / (y₁ * y₂) := by
                dsimp [t₁, t₂]; field_simp [hy₁, hy₂]; ring
              rw [hlam_eq, hα_eq, hβ_eq, ht_sub]
              dsimp [w₁, w₂]
              field_simp [hy₁, hy₂, sub_ne_zero.mpr hx, sub_ne_zero.mpr (Ne.symm hx), hdet]
              ring
            have hμ_fg : y₁ - lam * x₁ = -1 / β := by
              rw [hlam_fg]; field_simp [hβ_ne0]; linear_combination hμ_rel
            have hby₂ : β * y₂ = α * x₂ - 1 := by
              have h1 : β * (y₂ - y₁) = α * (x₂ - x₁) := by
                have : lam * (x₂ - x₁) = y₂ - y₁ := by rw [hlam_eq]; field_simp [sub_ne_zero.mpr (Ne.symm hx)]
                rw [hlam_fg] at this; field_simp [hβ_ne0] at this; linarith
              linarith [hμ_rel]
            exact ⟨hβ_ne0, hlam_fg, hμ_fg, hby₂⟩
        rcases hβ_rel with ⟨hβ_ne0, hlam_fg, hμ_fg, hby₂⟩
        -- Express y₃ in terms of (α, β, x₃): β * y₃ = 1 - α * x₃!
        have hby₃ : β * y₃ = 1 - α * x₃ := by
          have hy₃_def : y₃ = -(lam * x₃ + (y₁ - lam * x₁)) := by
            dsimp [y₃, x₃, W, integralWeierstrass, WeierstrassCurve.Affine.addY,
              WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
              WeierstrassCurve.Affine.addX]; ring
          rw [hy₃_def, hμ_fg, hlam_fg]; field_simp [hβ_ne0]; ring
        -- Prove y₃ ≠ 0!
        have hy₃_ne : y₃ ≠ 0 := by
          intro hy₃0
          have hadd_eq := (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hinv).1
          have hcub : x₃ ^ 3 + (a2 : ℚ) * x₃ ^ 2 + (a4 : ℚ) * x₃ + (a6 : ℚ) = 0 := by
            have hsc : y₃ ^ 2 = x₃ ^ 3 + (a2 : ℚ) * x₃ ^ 2 + (a4 : ℚ) * x₃ + (a6 : ℚ) :=
              short_curve_eq hadd_eq
            rw [hy₃0] at hsc; linarith
          have hx₃_int : PadicDiv p 0 x₃ := PadicDiv.monic_cubic_root_padic_int hp hcub
          have hαx₃ : α * x₃ = 1 := by rw [hy₃0, mul_zero] at hby₃; linarith
          have h1_div : PadicDiv p (2 * r) 1 := by
            rw [← hαx₃]; simpa using hα.mul hp hx₃_int
          exact PadicDiv.not_one hp (by omega) h1_div
        -- Formal-group Vieta identity: compare t^3 and t^2 coefficients!
        let c₃ : ℚ := 1 + (a2 : ℚ) * α + (a4 : ℚ) * α ^ 2 + (a6 : ℚ) * α ^ 3
        let c₂ : ℚ := (a2 : ℚ) * β + 2 * (a4 : ℚ) * α * β + 3 * (a6 : ℚ) * α ^ 2 * β
        have hc₃_sub : PadicDiv p 1 (c₃ - 1) := by
          have hA : PadicDiv p 1 ((a2 : ℚ) * α) := (hα.mul_int hp a2).mono (by omega)
          have hB : PadicDiv p 1 ((a4 : ℚ) * α ^ 2) := ((hα.pow hp 2).mul_int hp a4).mono (by omega)
          have hC : PadicDiv p 1 ((a6 : ℚ) * α ^ 3) := ((hα.pow hp 3).mul_int hp a6).mono (by omega)
          have : c₃ - 1 = (a2 : ℚ) * α + (a4 : ℚ) * α ^ 2 + (a6 : ℚ) * α ^ 3 := by dsimp [c₃]; ring
          rw [this]; exact (hA.add hp hB).add hp hC
        have hc₃_ne : c₃ ≠ 0 := by
          have := PadicDiv.one_add_ne_zero hp hc₃_sub; simpa [add_sub_cancel] using this
        have hc₂_div : PadicDiv p (3 * r) c₂ := by
          have hA : PadicDiv p (3 * r) ((a2 : ℚ) * β) := hβ.mul_int hp a2
          have hB : PadicDiv p (3 * r) (2 * (a4 : ℚ) * α * β) := by
            have := ((hα.mul hp hβ).mul_int hp (2 * a4)).mono (by omega : 3 * r ≤ 2 * r + 3 * r)
            push_cast at this; simpa [mul_assoc] using this
          have hC : PadicDiv p (3 * r) (3 * (a6 : ℚ) * α ^ 2 * β) := by
            have := (((hα.pow hp 2).mul hp hβ).mul_int hp (3 * a6)).mono (by omega : 3 * r ≤ 2 * (2 * r) + 3 * r)
            push_cast at this; simpa [mul_assoc] using this
          exact (hA.add hp hB).add hp hC
        -- Prove polynomial identity via our helper lemma `formal_kernel_vieta_diff`!
        let t₃ : ℚ := -x₃ / y₃
        let w₃ : ℚ := -1 / y₃
        have hfg_t : t₃ - (t₁ + t₂) = c₂ / c₃ :=
          formal_kernel_vieta_diff h₁.1 h₂.1 hinv rfl rfl hy₁ hy₂ hy₃_ne hβ_ne0
            hlam_fg hμ_fg hμ_rel hby₂ hby₃ hc₃_ne
        have hdiff_div : PadicDiv p (3 * r) (t₃ - (t₁ + t₂)) := by
          rw [hfg_t, show c₃ = 1 + (c₃ - 1) by ring]
          exact hc₂_div.div_one_add hp hc₃_sub
        have ht₃_div : PadicDiv p r t₃ := by
          have : t₃ = (t₁ + t₂) + (t₃ - (t₁ + t₂)) := by ring
          rw [this]
          exact (ht₁.add hp ht₂).add hp (hdiff_div.mono (by omega))
        have hw₃_eq : w₃ = α * t₃ - β := by
          dsimp [w₃, t₃]; field_simp [hy₃_ne]; linear_combination hby₃
        have hw₃_div : PadicDiv p (3 * r) w₃ := by
          rw [hw₃_eq]
          have hαt₃ : PadicDiv p (3 * r) (α * t₃) := by
            have := hα.mul hp ht₃_div
            rwa [show 2 * r + r = 3 * r by omega] at this
          exact hαt₃.sub hp hβ
        change InFormalKernel p r (WeierstrassCurve.Affine.Point.some x₃ y₃ _) ∧
            PadicDiv p (3 * r) (t₃ - (t₁ + t₂))
        exact ⟨⟨hy₃_ne, ht₃_div, hw₃_div⟩, hdiff_div⟩

/-- By induction, for every $m \ge 1$ and $P \in E_r(\mathbb{Q}_p)$ ($r \ge 1$, odd prime $p$),
    $m \cdot P \in E_r(\mathbb{Q}_p)$ and $t(m \cdot P) \equiv m \cdot t(P) \pmod{p^{3r} \mathbb{Z}_{(p)}}$. -/
theorem formal_kernel_nsmul {a2 a4 a6 : ℤ} [(integralWeierstrass a2 a4 a6).IsElliptic] {p r : ℕ}
    (hp : Nat.Prime p) (hodd : p ≠ 2) (hr : 1 ≤ r)
    {P : (integralWeierstrass a2 a4 a6).toAffine.Point}
    (hP : InFormalKernel p r P) (m : ℕ) :
    InFormalKernel p r (m • P) ∧
    PadicDiv p (3 * r) (tCoord (m • P) - (m : ℚ) * tCoord P) := by
  induction m with
  | zero =>
    simp only [zero_nsmul, Nat.cast_zero, zero_mul, sub_zero, tCoord]
    exact ⟨trivial, PadicDiv.zero p (3 * r) hp⟩
  | succ k ih =>
    rw [succ_nsmul]
    have hadd := formal_kernel_add hp hodd hr ih.1 hP
    refine ⟨hadd.1, ?_⟩
    have hsplit : tCoord (k • P + P) - (((k + 1 : ℕ) : ℚ) * tCoord P) =
        (tCoord (k • P + P) - (tCoord (k • P) + tCoord P))
        + (tCoord (k • P) - (k : ℚ) * tCoord P) := by
      push_cast; ring
    rw [hsplit]
    exact hadd.2.add hp ih.2

/-- Raising to the $p$-th multiple inside $E_r(\mathbb{Q}_p)$ increases the exact $p$-adic
    valuation of $t(P)$ by exactly $1$: from $r$ to $r + 1$ (since $3r \ge r + 2$ for all $r \ge 1$). -/
lemma formal_kernel_pmul_exact {a2 a4 a6 : ℤ} [(integralWeierstrass a2 a4 a6).IsElliptic] {p r : ℕ}
    (hp : Nat.Prime p) (hodd : p ≠ 2) (hr : 1 ≤ r)
    {P : (integralWeierstrass a2 a4 a6).toAffine.Point}
    (hP : InFormalKernel p r P) (hnot : ¬PadicDiv p (r + 1) (tCoord P)) :
    InFormalKernel p (r + 1) (p • P) ∧ ¬PadicDiv p (r + 2) (tCoord (p • P)) := by
  have hm := formal_kernel_nsmul hp hodd hr hP p
  have htP : PadicDiv p r (tCoord P) := by
    cases P with
    | zero => exact absurd (PadicDiv.zero p (r + 1) hp) hnot
    | some x y h => exact hP.2.1
  have hpt_ex := PadicDiv.mul_prime_exact hp htP hnot
  have hdiff : PadicDiv p (r + 2) (tCoord (p • P) - (p : ℚ) * tCoord P) :=
    hm.2.mono (by omega)
  have ht_ex := PadicDiv.exact_congr hp hpt_ex.1 hpt_ex.2 hdiff
  refine ⟨?_, ht_ex.2⟩
  cases hQ : (p • P) with
  | zero => exact trivial
  | some x y h =>
    have hQ_ker : InFormalKernel p r (.some x y h) := hQ ▸ hm.1
    rcases hQ_ker with ⟨hy, _, hw_old⟩
    have ht_new : PadicDiv p (r + 1) (-x / y) := by
      simpa [hQ, tCoord] using ht_ex.1
    have htw := short_tw_eq hy h.1
    set t := -x / y
    set w := -1 / y
    set uw := 1 - (a2 : ℚ) * t ^ 2 - (a4 : ℚ) * t * w - (a6 : ℚ) * w ^ 2
    have huw_sub : PadicDiv p 1 (uw - 1) := by
      have hA : PadicDiv p 1 ((a2 : ℚ) * t ^ 2) := ((ht_new.pow hp 2).mul_int hp a2).mono (by omega)
      have hB : PadicDiv p 1 ((a4 : ℚ) * t * w) := by
        have := ((ht_new.mul hp hw_old).mul_int hp a4).mono (by omega : 1 ≤ (r + 1) + 3 * r)
        simpa [mul_assoc] using this
      have hC : PadicDiv p 1 ((a6 : ℚ) * w ^ 2) := ((hw_old.pow hp 2).mul_int hp a6).mono (by omega)
      have : uw - 1 = -((a2 : ℚ) * t ^ 2 + (a4 : ℚ) * t * w + (a6 : ℚ) * w ^ 2) := by
        dsimp [uw]; ring
      rw [this]; exact ((hA.add hp hB).add hp hC).neg
    have huw_ne : uw ≠ 0 := by
      have := PadicDiv.one_add_ne_zero hp huw_sub; simpa [add_sub_cancel] using this
    have hw_eq : w = t ^ 3 / (1 + (uw - 1)) := by
      have : 1 + (uw - 1) = uw := by ring
      rw [this, eq_div_iff huw_ne]; dsimp [uw]; linear_combination htw
    have hw_new : PadicDiv p (3 * (r + 1)) w := by
      rw [hw_eq]
      exact (ht_new.pow hp 3).div_one_add hp huw_sub
    exact ⟨hy, ht_new, hw_new⟩

/-- **Theorem (Elementary $p$-Adic Formal-Group Torsion-Free Theorem).**
    On *any* integral short Weierstrass elliptic curve $y^2 = x^3 + a_2 x^2 + a_4 x + a_6$
    and *any* odd prime $p \ge 3$, every point $P \in E_r(\mathbb{Q}_p)$ ($r \ge 1$) with
    $t(P) \notin p^{r+1} \mathbb{Z}_{(p)}$ has **strictly infinite order**:
    $n \cdot P \neq \mathcal{O}$ for every integer $n \ge 1$.
    *(Zero Mazur's Theorem, zero Lutz–Nagell, purely elementary!)* -/
theorem formal_group_torsion_free {a2 a4 a6 : ℤ} [(integralWeierstrass a2 a4 a6).IsElliptic]
    {p r : ℕ} (hp : Nat.Prime p) (hodd : p ≠ 2) (hr : 1 ≤ r)
    {P : (integralWeierstrass a2 a4 a6).toAffine.Point}
    (hP : InFormalKernel p r P) (hnot : ¬PadicDiv p (r + 1) (tCoord P))
    {n : ℕ} (hn : 1 ≤ n) :
    n • P ≠ 0 := by
  induction n using Nat.strong_induction_on generalizing r P with
  | _ n ih =>
    by_cases hdvd : p ∣ n
    · rcases hdvd with ⟨k, rfl⟩
      have hk_pos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hn
        · exact hpos
      have hk_lt : k < p * k := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hpm := formal_kernel_pmul_exact hp hodd hr hP hnot
      have hsmul : (p * k) • P = k • (p • P) := by
        rw [mul_comm, mul_nsmul']
      rw [hsmul]
      exact ih k hk_lt (by omega) hpm.1 hpm.2 hk_pos
    · have hm := formal_kernel_nsmul hp hodd hr hP n
      have htP : PadicDiv p r (tCoord P) := by
        cases P with
        | zero => exact absurd (PadicDiv.zero p (r + 1) hp) hnot
        | some x y h => exact hP.2.1
      have hnt := PadicDiv.mul_nat_exact hp hdvd htP hnot
      have hdiff : PadicDiv p (r + 1) (tCoord (n • P) - (n : ℚ) * tCoord P) :=
        hm.2.mono (by omega)
      have hex := PadicDiv.exact_congr hp hnt.1 hnt.2 hdiff
      intro hzero
      rw [hzero] at hex
      exact hex.2 (PadicDiv.zero p (r + 1) hp)

/-! ## Part 3: Zero-Mazur Proof of Infinite Order on $E_1^{(3)}(\mathbb{Q})$ -/

/-- Exact integral short Weierstrass model of the base $k = 3$ quartic curve $E_1^{(3)}$ at $u = -4$:
    $W^2 = U^3 + 8104 U^2 + 1958080 U + 120102400$. -/
def E1_k3 : WeierstrassCurve ℚ := integralWeierstrass 8104 1958080 120102400

instance : E1_k3.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, E1_k3, integralWeierstrass]
  norm_num

lemma E1_k3_P0_nonsingular : E1_k3.toAffine.Nonsingular 360 43840 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp [E1_k3, integralWeierstrass, WeierstrassCurve.toAffine]
  norm_num

/-- The rational base point $P_0 = (360, 43840) \in E_1^{(3)}(\mathbb{Q})$ corresponding to $[P_0^- - P_0^+]$. -/
def P0_k3 : E1_k3.toAffine.Point :=
  .some 360 43840 E1_k3_P0_nonsingular

lemma E1_k3_2P0_nonsingular :
    E1_k3.toAffine.Nonsingular (-(2187000 : ℚ) / 18769) ((1609935040 : ℚ) / 2571353) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp [E1_k3, integralWeierstrass, WeierstrassCurve.toAffine]
  norm_num

/-- Exact doubling formula on $E_1^{(3)}(\mathbb{Q})$:
    $2 \cdot P_0 = (-2187000 / 137^2,\, 1609935040 / 137^3)$. -/
lemma two_smul_P0_k3 :
    (2 : ℕ) • P0_k3 = .some (-(2187000 : ℚ) / 18769) ((1609935040 : ℚ) / 2571353) E1_k3_2P0_nonsingular := by
  rw [two_nsmul]
  dsimp [P0_k3]
  have hne : ¬((360 : ℚ) = 360 ∧ (43840 : ℚ) = E1_k3.toAffine.negY 360 43840) := by
    simp [E1_k3, integralWeierstrass, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
    norm_num
  rw [WeierstrassCurve.Affine.Point.add_some hne]
  congr 1
  · simp [E1_k3, integralWeierstrass, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX]
    norm_num
  · simp [E1_k3, integralWeierstrass, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX]
    norm_num

/-- **Theorem (Zero-Mazur Infinite Order of $[P_0^- - P_0^+]$ on $E_1^{(3)}(\mathbb{Q})$).**
    For *every* integer $n \ge 1$, $n \cdot P_0 \neq \mathcal{O}$ on $E_1^{(3)}(\mathbb{Q})$.
    Proved purely in Lean 4 via $2 P_0 \in E_1(\mathbb{Q}_{137})$ and `formal_group_torsion_free`,
    **completely eliminating Mazur's Torsion Theorem** from the base case $\mathcal{H}(3)$! -/
theorem e1_k3_infinite_order {n : ℕ} (hn : 1 ≤ n) : n • P0_k3 ≠ 0 := by
  have hp137 : Nat.Prime 137 := by norm_num
  have hodd137 : (137 : ℕ) ≠ 2 := by omega
  set Q := (2 : ℕ) • P0_k3
  have hQ_ker : InFormalKernel 137 1 Q := by
    dsimp [Q]; rw [two_smul_P0_k3]
    refine ⟨by norm_num, ?_, ?_⟩
    · refine ⟨54675, 40248376, by norm_num, by norm_num⟩
    · refine ⟨-1, 1609935040, by norm_num, by norm_num⟩
  have hQ_not : ¬PadicDiv 137 2 (tCoord Q) := by
    dsimp [Q]; rw [two_smul_P0_k3]; dsimp [tCoord]
    rintro ⟨a, b, hb, heq⟩
    have hbq : (b : ℚ) ≠ 0 := PadicDiv.b_ne_zero hp137 hb
    have hZ : (54675 : ℤ) * b = 137 * (40248376 * a) := by
      have hq : (((54675 : ℤ) * b : ℤ) : ℚ) = ((137 * (40248376 * a) : ℤ) : ℚ) := by
        push_cast
        have hsimp : -(-(2187000 : ℚ) / 18769) / ((1609935040 : ℚ) / 2571353) =
            (137 : ℚ) * 54675 / 40248376 := by norm_num
        rw [hsimp] at heq
        push_cast at heq
        field_simp [hbq] at heq
        linarith
      exact Int.cast_injective hq
    have hpZ : Prime (137 : ℤ) := Nat.prime_iff_prime_int.mp hp137
    have hdvd : (137 : ℤ) ∣ 54675 * b := ⟨40248376 * a, hZ⟩
    exact (hpZ.dvd_mul.mp hdvd).elim (by norm_num) hb
  intro hzero
  have h2n : n • Q = 0 := by
    dsimp [Q]
    rw [← mul_nsmul', mul_comm, mul_nsmul', hzero, nsmul_zero]
  haveI : (integralWeierstrass 8104 1958080 120102400).IsElliptic :=
    inferInstanceAs E1_k3.IsElliptic
  exact formal_group_torsion_free hp137 hodd137 le_rfl hQ_ker hQ_not hn h2n

/-! ## Part 4: Universal 3-Torsion Derivative $\psi_3'(0) = 196608\, a\, \delta_Q^{10}\, n_1\, c_0^5$ -/

/-- Dual-number arithmetic `(f(0), f'(0))` over a field `K` (representing `f(0) + f'(0) ε mod ε^2`). -/
private def dAdd {K : Type*} [Field K] (u v : K × K) : K × K := (u.1 + v.1, u.2 + v.2)
private def dSub {K : Type*} [Field K] (u v : K × K) : K × K := (u.1 - v.1, u.2 - v.2)
private def dMul {K : Type*} [Field K] (u v : K × K) : K × K := (u.1 * v.1, u.1 * v.2 + u.2 * v.1)
private def dDiv {K : Type*} [Field K] (u v : K × K) : K × K :=
  (u.1 / v.1, (u.2 * v.1 - u.1 * v.2) / v.1 ^ 2)

/-- Exact dual-number quartic coefficients `(c_i(0), c_i'(0))` of $D_2(\varepsilon, y)$
    for any valid $m$-solution with translated parameters `(a, n0, n1, dQ, n5)`. -/
lemma universal_D2_dual_coeffs {K : Type*} [CommRing K] (a n0 n1 dQ n5 : K) :
    let c0 := a * n0 + n1
    let s0 := (c0, -n0)
    let s1 := (0, -n1)
    let s2 := (0, a * n1)
    let s3 := (dQ, -a ^ 2 * n1)
    let s4 := (n5 + a * (dQ - a ^ 3 * n1), -(dQ - a ^ 3 * n1))
    -- Leading-coefficient formula for D_2(ε, y) = ∑ C_i(ε) y^i modulo ε^2:
    let m (u v : K × K) : K × K := (u.1 * v.1, u.1 * v.2 + u.2 * v.1)
    let sub (u v : K × K) : K × K := (u.1 - v.1, u.2 - v.2)
    let add (u v : K × K) : K × K := (u.1 + v.1, u.2 + v.2)
    let d_c4 := sub (m (sub (m s0 s3) (m s1 s2)) (sub (m s0 s3) (m s1 s2)))
      (m (4, 0) (m (sub (m s2 s2) (m s1 s3)) (sub (m s1 s1) (m s0 s2))))
    let d_c3 := add (sub (sub (add (add
      (m (-2, 0) (m s0 (m s0 (m s3 s4))))
      (m (6, 0) (m s0 (m s1 (m s2 s4)))))
      (m (4, 0) (m s0 (m s1 (m s3 s3)))))
      (m (6, 0) (m s0 (m s2 (m s2 s3)))))
      (m (4, 0) (m s1 (m s1 (m s1 s4)))))
      (m (2, 0) (m s1 (m s2 (m s2 s2))))
    let d_c2 := sub (add (sub (add (add (sub (sub
      (m s0 (m s0 (m s4 s4)))
      (m (2, 0) (m s0 (m s1 (m s3 s4)))))
      (m (6, 0) (m s0 (m s2 (m s2 s4)))))
      (m (6, 0) (m s0 (m s2 (m s3 s3)))))
      (m (6, 0) (m s1 (m s1 (m s2 s4)))))
      (m (8, 0) (m s1 (m s1 (m s3 s3)))))
      (m (6, 0) (m s1 (m s2 (m s2 s3)))))
      (m (3, 0) (m s2 (m s2 (m s2 s2))))
    let d_c1 := add (sub (add (sub (add
      (m (-2, 0) (m s0 (m s1 (m s4 s4))))
      (m (6, 0) (m s0 (m s2 (m s3 s4)))))
      (m (4, 0) (m s0 (m s3 (m s3 s3)))))
      (m (4, 0) (m s1 (m s1 (m s3 s4)))))
      (m (6, 0) (m s1 (m s2 (m s2 s4)))))
      (m (2, 0) (m s2 (m s2 (m s2 s3))))
    let d_c0 := sub (add (add (sub
      (m s1 (m s1 (m s4 s4)))
      (m (6, 0) (m s1 (m s2 (m s3 s4)))))
      (m (4, 0) (m s1 (m s3 (m s3 s3)))))
      (m (4, 0) (m s2 (m s2 (m s2 s4)))))
      (m (3, 0) (m s2 (m s2 (m s3 s3))))
    d_c4 = (dQ ^ 2 * c0 ^ 2, -2 * dQ * c0 * (a ^ 3 * n0 * n1 + a ^ 2 * n1 ^ 2 + dQ * n0)) ∧
    d_c3 = (2 * dQ * c0 ^ 2 * (a ^ 4 * n1 - a * dQ - n5),
      -2 * c0 * (a ^ 7 * n0 * n1 ^ 2 + a ^ 6 * n1 ^ 3 + 2 * a ^ 4 * dQ * n0 * n1
        - a ^ 3 * n0 * n1 * n5 - a ^ 2 * n1 ^ 2 * n5 - 3 * a * dQ ^ 2 * n0
        + dQ ^ 2 * n1 - 2 * dQ * n0 * n5)) ∧
    d_c2 = (c0 ^ 2 * (a ^ 4 * n1 - a * dQ - n5) ^ 2,
      -2 * c0 * (2 * a ^ 8 * n0 * n1 ^ 2 + a ^ 7 * n1 ^ 3 - 4 * a ^ 5 * dQ * n0 * n1
        - a ^ 4 * dQ * n1 ^ 2 - 3 * a ^ 4 * n0 * n1 * n5 - a ^ 3 * n1 ^ 2 * n5
        + 2 * a ^ 2 * dQ ^ 2 * n0 - 3 * a * dQ ^ 2 * n1 + 3 * a * dQ * n0 * n5 + n0 * n5 ^ 2)) ∧
    d_c1 = (-4 * dQ ^ 3 * c0,
      2 * (a ^ 9 * n0 * n1 ^ 3 + a ^ 8 * n1 ^ 4 - 5 * a ^ 6 * dQ * n0 * n1 ^ 2
        - 5 * a ^ 5 * dQ * n1 ^ 3 - 2 * a ^ 5 * n0 * n1 ^ 2 * n5 - 2 * a ^ 4 * n1 ^ 3 * n5
        + 10 * a ^ 3 * dQ ^ 2 * n0 * n1 + 10 * a ^ 2 * dQ ^ 2 * n1 ^ 2
        + 5 * a ^ 2 * dQ * n0 * n1 * n5 + 5 * a * dQ * n1 ^ 2 * n5
        + a * n0 * n1 * n5 ^ 2 + 2 * dQ ^ 3 * n0 + n1 ^ 2 * n5 ^ 2)) ∧
    d_c0 = (0, -4 * dQ ^ 3 * n1) := by
  dsimp only
  refine ⟨Prod.ext (by ring) (by ring), Prod.ext (by ring) (by ring),
          Prod.ext (by ring) (by ring), Prod.ext (by ring) (by ring),
          Prod.ext (by ring) (by ring)⟩

/-- **Theorem (Lemma 2.3(2) — Universal 3-Torsion Derivative Identity).**
    For *every* valid $m$-solution with translated parameters `(a, n0, n1, dQ, n5)`
    satisfying `c0 := a * n0 + n1 ≠ 0` and `dQ ≠ 0`, the 3-division polynomial of
    $[Q_\infty^- - Q_\infty^+]$ on $E_2(\varepsilon)$ expands in dual numbers as
    $$\psi_3(0) = 0, \qquad \psi_3'(0) = 196608\, a\, \delta_Q^{10}\, n_1\, c_0^5.$$ -/
theorem universal_psi3_derivative {K : Type*} [Field K] [CharZero K]
    (a n0 n1 dQ n5 : K) (hc0 : a * n0 + n1 ≠ 0) (hdQ : dQ ≠ 0) :
    let c0 := a * n0 + n1
    let d_c4 : K × K := (dQ ^ 2 * c0 ^ 2, -2 * dQ * c0 * (a ^ 3 * n0 * n1 + a ^ 2 * n1 ^ 2 + dQ * n0))
    let d_c3 : K × K := (2 * dQ * c0 ^ 2 * (a ^ 4 * n1 - a * dQ - n5),
      -2 * c0 * (a ^ 7 * n0 * n1 ^ 2 + a ^ 6 * n1 ^ 3 + 2 * a ^ 4 * dQ * n0 * n1
        - a ^ 3 * n0 * n1 * n5 - a ^ 2 * n1 ^ 2 * n5 - 3 * a * dQ ^ 2 * n0
        + dQ ^ 2 * n1 - 2 * dQ * n0 * n5))
    let d_c2 : K × K := (c0 ^ 2 * (a ^ 4 * n1 - a * dQ - n5) ^ 2,
      -2 * c0 * (2 * a ^ 8 * n0 * n1 ^ 2 + a ^ 7 * n1 ^ 3 - 4 * a ^ 5 * dQ * n0 * n1
        - a ^ 4 * dQ * n1 ^ 2 - 3 * a ^ 4 * n0 * n1 * n5 - a ^ 3 * n1 ^ 2 * n5
        + 2 * a ^ 2 * dQ ^ 2 * n0 - 3 * a * dQ ^ 2 * n1 + 3 * a * dQ * n0 * n5 + n0 * n5 ^ 2))
    let d_c1 : K × K := (-4 * dQ ^ 3 * c0,
      2 * (a ^ 9 * n0 * n1 ^ 3 + a ^ 8 * n1 ^ 4 - 5 * a ^ 6 * dQ * n0 * n1 ^ 2
        - 5 * a ^ 5 * dQ * n1 ^ 3 - 2 * a ^ 5 * n0 * n1 ^ 2 * n5 - 2 * a ^ 4 * n1 ^ 3 * n5
        + 10 * a ^ 3 * dQ ^ 2 * n0 * n1 + 10 * a ^ 2 * dQ ^ 2 * n1 ^ 2
        + 5 * a ^ 2 * dQ * n0 * n1 * n5 + 5 * a * dQ * n1 ^ 2 * n5
        + a * n0 * n1 * n5 ^ 2 + 2 * dQ ^ 3 * n0 + n1 ^ 2 * n5 ^ 2))
    let d_c0 : K × K := (0, -4 * dQ ^ 3 * n1)
    let d0 := dQ * c0
    let d1 := d_c4.2 / (2 * d0)
    let dd : K × K := (d0, d1)
    let A2 := dDiv d_c3 (dMul (2, 0) dd)
    let B2 := dDiv (dSub d_c2 (dMul A2 A2)) (dMul (2, 0) dd)
    let j3 := dMul (-8, 0) dd
    let j2 := dMul (4, 0) d_c2
    let j1 := dSub (dMul (dMul (8, 0) dd) d_c0) (dMul (dMul (4, 0) A2) d_c1)
    let W2 := j2
    let W1 := dMul j1 j3
    let XQ := dMul j3 B2
    let YQ := dMul j3 (dSub (dMul (dMul (2, 0) A2) B2) d_c1)
    let t1 := dAdd (dAdd (dMul (3, 0) (dMul XQ XQ)) (dMul (2, 0) (dMul W2 XQ))) W1
    let t2 := dMul (4, 0) (dMul (dMul YQ YQ) (dAdd (dMul (3, 0) XQ) W2))
    let psi3 := dSub (dMul t1 t1) t2
    psi3.1 = 0 ∧ psi3.2 = 196608 * a * dQ ^ 10 * n1 * c0 ^ 5 := by
  intro c0 d_c4 d_c3 d_c2 d_c1 d_c0 d0 d1 dd A2 B2 j3 j2 j1 W2 W1 XQ YQ t1 t2 psi3
  have hc0' : c0 ≠ 0 := hc0
  have hd0 : d0 ≠ 0 := mul_ne_zero hdQ hc0'
  have hd1_eq : d1 = -(a ^ 3 * n0 * n1 + a ^ 2 * n1 ^ 2 + dQ * n0) := by
    dsimp [d1, d_c4, d0]
    field_simp [hdQ, hc0']
  have hA2_1 : A2.1 = c0 * (a ^ 4 * n1 - a * dQ - n5) := by
    dsimp [A2, dDiv, dMul, d_c3, dd, d0]; field_simp [hdQ, hc0']
  have hA2_2 : A2.2 = -2 * a ^ 4 * n0 * n1 - a ^ 3 * n1 ^ 2 + 2 * a * dQ * n0 - dQ * n1 + n0 * n5 := by
    dsimp [A2, dDiv, dMul, d_c3, dd, d0]; rw [hd1_eq]; field_simp [hdQ, hc0']; dsimp [c0]; ring
  have hB2_1 : B2.1 = 0 := by
    dsimp [B2, dDiv, dSub, dMul, d_c2, dd, d0]; rw [hA2_1]; field_simp [hdQ, hc0']; ring
  have hB2_2 : B2.2 = n1 * (a ^ 4 * n1 + 2 * a * dQ - n5) := by
    dsimp [B2, dDiv, dSub, dMul, d_c2, dd, d0]; rw [hA2_1, hA2_2, hd1_eq]; field_simp [hdQ, hc0']; dsimp [c0]; ring
  have hXQ : XQ = (0, -8 * d0 * B2.2) := by
    refine Prod.ext ?_ ?_
    · dsimp [XQ, j3, dMul, dd]; rw [hB2_1]; ring
    · dsimp [XQ, j3, dMul, dd]; rw [hB2_1]; ring
  have hYQ1 : YQ.1 = -32 * dQ ^ 4 * c0 ^ 2 := by
    dsimp [YQ, j3, dSub, dMul, dd, d_c1, d0]; rw [hB2_1]; ring
  have hW2_1 : W2.1 = 4 * c0 ^ 2 * (a ^ 4 * n1 - a * dQ - n5) ^ 2 := by
    dsimp [W2, j2, dMul, d_c2]; ring
  have hW1_1 : W1.1 = -128 * dQ ^ 4 * c0 ^ 3 * (a ^ 4 * n1 - a * dQ - n5) := by
    dsimp [W1, j1, j3, dSub, dMul, dd, d_c0, d_c1, d0]; rw [hA2_1]; ring
  have hW1_2 : W1.2 = 8 * d0 * (4 * (A2.1 * d_c1.2 + A2.2 * d_c1.1) - 8 * d0 * d_c0.2)
      + 8 * d1 * (4 * A2.1 * d_c1.1) := by
    dsimp [W1, j1, j3, dSub, dMul, dd, d_c0]; ring
  have hYQ2 : YQ.2 = -8 * d0 * (2 * A2.1 * B2.2 - d_c1.2) + 8 * d1 * d_c1.1 := by
    dsimp [YQ, j3, dSub, dMul, dd]; rw [hB2_1]; ring
  have ht1_1 : t1.1 = W1.1 := by
    dsimp [t1, dAdd, dMul]; rw [hXQ]; ring
  have ht1_2 : t1.2 = 2 * W2.1 * XQ.2 + W1.2 := by
    dsimp [t1, dAdd, dMul]; rw [hXQ]; ring
  have ht2_1 : t2.1 = 4 * YQ.1 ^ 2 * W2.1 := by
    dsimp [t2, dAdd, dMul]; rw [hXQ]; ring
  have ht2_2 : t2.2 = 4 * (YQ.1 ^ 2 * (3 * XQ.2 + W2.2) + 2 * YQ.1 * YQ.2 * W2.1) := by
    dsimp [t2, dAdd, dMul]; rw [hXQ]; ring
  constructor
  · dsimp [psi3, dSub, dMul]
    rw [ht1_1, ht2_1, hW1_1, hYQ1, hW2_1]
    ring
  · dsimp [psi3, dSub, dMul]
    rw [ht1_1, ht1_2, ht2_2, hW1_1, hW1_2, hYQ1, hYQ2, hW2_1, hXQ, hA2_1, hA2_2, hB2_2, hd1_eq]
    dsimp [W2, j2, dMul, d_c0, d_c1, d_c2, d0, c0]
    ring

/-! ## Part 5: Elementary Kronecker Density on $\mathbb{R} / \mathbb{Z}$ (Pigeonhole Principle) -/

/-- **Theorem (Kronecker Density on $S^1 = \mathbb{R}/\mathbb{Z}$).**
    If $\alpha \in \mathbb{R}$ has infinite order modulo $1$ (i.e., $n \alpha \notin \mathbb{Z}$
    for every integer $n \ge 1$), then for every target $x \in \mathbb{R}$ and tolerance
    $\varepsilon > 0$, there exist $m \ge 1$ and $k \in \mathbb{Z}$ with
    $|m \alpha - k - x| < \varepsilon$. -/
theorem kronecker_dense_mod_one {α : ℝ}
    (hirr : ∀ n : ℕ, 1 ≤ n → ∀ k : ℤ, (n : ℝ) * α ≠ (k : ℝ))
    (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (k : ℤ), 1 ≤ m ∧ |(m : ℝ) * α - (k : ℝ) - x| < ε := by
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / ε)
  set M : ℕ := max N 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hinv_lt : (1 : ℝ) / (M : ℝ) < ε := by
    have hM_gt : 1 / ε < (M : ℝ) := lt_of_lt_of_le hN_gt (by exact_mod_cast le_max_left N 2)
    rw [div_lt_iff₀ hM_pos]
    have := (div_lt_iff₀ hε).mp hM_gt
    linarith
  let f : Fin (M + 1) → Fin M := fun j =>
    let y := Int.fract ((j.1 : ℝ) * α)
    ⟨Nat.floor ((M : ℝ) * y), by
      have hy0 : 0 ≤ y := Int.fract_nonneg _
      have hy1 : y < 1 := Int.fract_lt_one _
      have hmul : (M : ℝ) * y < (M : ℝ) := by nlinarith
      exact (Nat.floor_lt (by positivity)).mpr hmul⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  obtain ⟨a, b, hab, hbuck⟩ : ∃ a b : ℕ, a < b ∧
      Nat.floor ((M : ℝ) * Int.fract ((a : ℝ) * α)) =
      Nat.floor ((M : ℝ) * Int.fract ((b : ℝ) * α)) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i.1, j.1, hlt, congrArg Fin.val hfeq⟩
    · exact ⟨j.1, i.1, hgt, (congrArg Fin.val hfeq).symm⟩
  set d : ℕ := b - a
  have hd_pos : 1 ≤ d := by omega
  set k₀ : ℤ := ⌊(b : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋
  set δ : ℝ := (d : ℝ) * α - (k₀ : ℝ)
  have hδ_eq : δ = Int.fract ((b : ℝ) * α) - Int.fract ((a : ℝ) * α) := by
    dsimp only [δ, k₀, d]
    rw [Int.fract, Int.fract, Nat.cast_sub (le_of_lt hab)]
    push_cast; ring
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have : (d : ℝ) * α = (k₀ : ℝ) := by dsimp [δ] at h0; linarith
    exact hirr d hd_pos k₀ this
  have hδ_abs : |δ| < 1 / (M : ℝ) := by
    rw [hδ_eq]
    set ya := Int.fract ((a : ℝ) * α)
    set yb := Int.fract ((b : ℝ) * α)
    set q : ℕ := Nat.floor ((M : ℝ) * ya)
    have hqa_lo : (q : ℝ) ≤ (M : ℝ) * ya := Nat.floor_le (by positivity [Int.fract_nonneg ((a : ℝ) * α)])
    have hqa_hi : (M : ℝ) * ya < (q : ℝ) + 1 := Nat.lt_floor_add_one _
    have hqb_lo : (q : ℝ) ≤ (M : ℝ) * yb := by
      have : q = Nat.floor ((M : ℝ) * yb) := hbuck
      rw [this]
      exact Nat.floor_le (by positivity [Int.fract_nonneg ((b : ℝ) * α)])
    have hqb_hi : (M : ℝ) * yb < (q : ℝ) + 1 := by
      have : q = Nat.floor ((M : ℝ) * yb) := hbuck
      rw [this]
      exact Nat.lt_floor_add_one _
    have hMabs : |(M : ℝ) * (yb - ya)| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hM_pos] at hMabs
    exact (lt_div_iff₀' hM_pos).mpr hMabs
  have hδ_lt_ε : |δ| < ε := lt_trans hδ_abs hinv_lt
  set tx : ℝ := Int.fract x
  have htx0 : 0 ≤ tx := Int.fract_nonneg x
  have htx1 : tx < 1 := Int.fract_lt_one x
  rcases lt_or_gt_of_ne hδ_ne with hδ_neg | hδ_pos
  · have hnd : 0 < -δ := by linarith
    set r : ℕ := Nat.floor ((1 - tx) / (-δ)) + 1
    have hr_pos : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
    have hr_lo : (1 - tx) / (-δ) < (r : ℝ) := by
      dsimp only [r]; push_cast; exact Nat.lt_floor_add_one _
    have hr_hi : (r : ℝ) ≤ (1 - tx) / (-δ) + 1 := by
      dsimp only [r]; push_cast
      linarith [Nat.floor_le (show 0 ≤ (1 - tx) / (-δ) by positivity)]
    have hstep_lo : 1 - tx < (r : ℝ) * (-δ) := (div_lt_iff₀ hnd).mp hr_lo
    have hstep_hi : (r : ℝ) * (-δ) ≤ (1 - tx) + (-δ) := by
      have := mul_le_mul_of_nonneg_right hr_hi (le_of_lt hnd)
      have hdiv : ((1 - tx) / (-δ) + 1) * (-δ) = (1 - tx) + (-δ) := by
        field_simp [ne_of_gt hnd]; ring
      linarith
    refine ⟨r * d, (r : ℤ) * k₀ - ⌊x⌋ - 1, Nat.mul_le_mul hr_pos hd_pos, ?_⟩
    have heq : ((r * d : ℕ) : ℝ) * α - (((r : ℤ) * k₀ - ⌊x⌋ - 1 : ℤ) : ℝ) - x =
        (r : ℝ) * δ + 1 - tx := by
      dsimp only [δ, tx]; rw [Int.fract]; push_cast; ring
    rw [heq, abs_lt]
    have hnd_lt : -δ < ε := by rw [abs_of_neg hδ_neg] at hδ_lt_ε; exact hδ_lt_ε
    constructor <;> linarith
  · set r : ℕ := Nat.floor (tx / δ) + 1
    have hr_pos : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
    have hr_lo : tx / δ < (r : ℝ) := by
      dsimp only [r]; push_cast; exact Nat.lt_floor_add_one _
    have hr_hi : (r : ℝ) ≤ tx / δ + 1 := by
      dsimp only [r]; push_cast
      linarith [Nat.floor_le (show 0 ≤ tx / δ by positivity)]
    have hstep_lo : tx < (r : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hr_lo
    have hstep_hi : (r : ℝ) * δ ≤ tx + δ := by
      have := mul_le_mul_of_nonneg_right hr_hi (le_of_lt hδ_pos)
      have hdiv : (tx / δ + 1) * δ = tx + δ := by field_simp [ne_of_gt hδ_pos]
      linarith
    refine ⟨r * d, (r : ℤ) * k₀ - ⌊x⌋, Nat.mul_le_mul hr_pos hd_pos, ?_⟩
    have heq : ((r * d : ℕ) : ℝ) * α - (((r : ℤ) * k₀ - ⌊x⌋ : ℤ) : ℝ) - x =
        (r : ℝ) * δ - tx := by
      dsimp only [δ, tx]; rw [Int.fract]; push_cast; ring
    rw [heq, abs_lt]
    have hd_lt : δ < ε := by rw [abs_of_pos hδ_pos] at hδ_lt_ε; exact hδ_lt_ε
    constructor <;> linarith

end SumOfSquareRoots

