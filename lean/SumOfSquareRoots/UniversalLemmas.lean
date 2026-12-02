import Mathlib

namespace SumOfSquareRoots

/-!
# Universal Algebraic Lemmas for the General-$k$ Prony / Quartic Reduction

We formalize the core algebraic building blocks of the general-$k$ theory
(Proposition 1.1, Lemmas 2.2--2.3, and Section 3 algebraic identities):
1. `vandermonde_wall_moments`: Proposition 1.1 algebraic core — if $s$ distinct real
   nodes $\tau_1, \dots, \tau_s$ with weights $W_1, \dots, W_s$ annihilate moments
   $m = 0, \dots, s - 1$, then $W_1 = \dots = W_s = 0$.
2. `leading_coeff_identity` (Lemma 2.2(1)): The $x^4$ coefficient of $D(A_x)$ is
   identically $D(B)$.
3. `automatic_rational_square` (Lemma 2.2(2)): At any valid $(k-1)$-solution,
   $D(B) = (c_0 \delta)^2$.
4. `universal_D2_zero` (Lemma 2.3(1)): At $\varepsilon = 0$,
   $D_2(0, y) = c_0^2 \delta_Q^2 y^2 (y - s_4)^2 - 4 c_0 \delta_Q^3 y$.
5. `universal_U1_limit` (Section 3.2 Step 1): Exact $m$-independent $R \to \infty$
   quartic scaling limit $U_1(\xi) = \delta^4 \xi^2 ((4\lambda - 3)\xi^2 + 2\xi - 3)$.
6. `z_center_norm_sq` and `z_center_not_root_of_unity` (Section 3.2 Step 3): Exact
   algebraic proof that $z = (23 + 7 i \sqrt{3})/26 \in \mathbb{C}$ satisfies
   $|z|^2 = 1$ and $z^n \neq 1$ for every integer $n \ge 1$.
7. `base_k2_moments`: Base $k = 2$ realization at $u = -4$ with $(t_1, t_2) = (0, 6)$
   and weights $(4/3, 2/3)$ matching $\mu_0, \dots, \mu_3$ and missing $\mu_4$.
-/

/-- The 2-atom Prony discriminant numerator `D(ν₀, ν₁, ν₂, ν₃)`. -/
def discTwoAtom {R : Type*} [CommRing R] (ν0 ν1 ν2 ν3 : R) : R :=
  let det := ν1 ^ 2 - ν0 * ν2
  let s_num := -ν2 * ν1 + ν3 * ν0
  let p_num := -ν1 * ν3 + ν2 ^ 2
  s_num ^ 2 - 4 * p_num * det

/-- **Proposition 1.1 (Vandermonde Wall — Algebraic Core).**
    If `s` pairwise distinct real nodes `τ : Fin s → ℝ` and weights `W : Fin s → ℝ`
    satisfy `∑ ℓ, W ℓ * (τ ℓ)^m = 0` for all `m : Fin s`, then `W = 0`. -/
theorem vandermonde_wall_moments {s : ℕ} (τ W : Fin s → ℝ)
    (hτ : Function.Injective τ)
    (hmom : ∀ m : Fin s, ∑ ℓ : Fin s, W ℓ * (τ ℓ) ^ (m : ℕ) = 0) :
    ∀ ℓ : Fin s, W ℓ = 0 := by
  have hdet_ne : (Matrix.vandermonde τ).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (fun h => ne_of_gt hj (hτ h))
  have hdet_T_ne : (Matrix.transpose (Matrix.vandermonde τ)).det ≠ 0 := by
    rw [Matrix.det_transpose]; exact hdet_ne
  have hmul : (Matrix.transpose (Matrix.vandermonde τ)).mulVec W = 0 := by
    ext m
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    simpa only [mul_comm] using hmom m
  have hW : W = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_T_ne hmul
  intro ℓ
  exact congrFun hW ℓ

/-- **Lemma 2.2(1) (Leading-Coefficient Identity).**
    For shifted moments `ν_m(x) = σ_{m+1} - x * σ_m`, `D(ν_0(x), ..., ν_3(x))` is a
    polynomial of degree `≤ 4` in `x` whose `x^4` coefficient is identically
    `D(σ_0, σ_1, σ_2, σ_3)`. -/
theorem leading_coeff_identity {R : Type*} [CommRing R] (σ0 σ1 σ2 σ3 σ4 : R) :
    ∃ c3 c2 c1 c0 : R, ∀ x : R,
      discTwoAtom (σ1 - x * σ0) (σ2 - x * σ1) (σ3 - x * σ2) (σ4 - x * σ3) =
        discTwoAtom σ0 σ1 σ2 σ3 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 := by
  refine ⟨
    -2 * σ0 ^ 2 * σ3 * σ4 + 6 * σ0 * σ1 * σ2 * σ4 + 4 * σ0 * σ1 * σ3 ^ 2
      - 6 * σ0 * σ2 ^ 2 * σ3 - 4 * σ1 ^ 3 * σ4 + 2 * σ1 * σ2 ^ 3,
    σ0 ^ 2 * σ4 ^ 2 - 2 * σ0 * σ1 * σ3 * σ4 - 6 * σ0 * σ2 ^ 2 * σ4 + 6 * σ0 * σ2 * σ3 ^ 2
      + 6 * σ1 ^ 2 * σ2 * σ4 - 8 * σ1 ^ 2 * σ3 ^ 2 + 6 * σ1 * σ2 ^ 2 * σ3 - 3 * σ2 ^ 4,
    -2 * σ0 * σ1 * σ4 ^ 2 + 6 * σ0 * σ2 * σ3 * σ4 - 4 * σ0 * σ3 ^ 3
      + 4 * σ1 ^ 2 * σ3 * σ4 - 6 * σ1 * σ2 ^ 2 * σ4 + 2 * σ2 ^ 3 * σ3,
    σ1 ^ 2 * σ4 ^ 2 - 6 * σ1 * σ2 * σ3 * σ4 + 4 * σ1 * σ3 ^ 3
      + 4 * σ2 ^ 3 * σ4 - 3 * σ2 ^ 2 * σ3 ^ 2,
    fun x => by simp only [discTwoAtom]; ring⟩

/-- **Lemma 2.2(2) (Automatic Rational Square).**
    For shifted moments `(c0, c0*t0, c0*t0^2, c0*t0^3 + δ)` coming from a valid
    `(k-1)`-solution after dividing out the prefix `t_1, ..., t_{L-1}`, the
    discriminant `D(B)` is the exact square `(c0 * δ)^2`. -/
theorem automatic_rational_square {R : Type*} [CommRing R] (c0 t0 δ : R) :
    discTwoAtom c0 (c0 * t0) (c0 * t0 ^ 2) (c0 * t0 ^ 3 + δ) = (c0 * δ) ^ 2 := by
  simp only [discTwoAtom]
  ring

/-- **Lemma 2.3(1) (Universal `ε = 0` Quartic).**
    At `ε = 0`, shifting `(c0, 0, 0, δQ, s4 * δQ)` by `y` yields the universal quartic
    `D_2(0, y) = c0^2 * δQ^2 * y^2 * (y - s4)^2 - 4 * c0 * δQ^3 * y`. -/
theorem universal_D2_zero {R : Type*} [CommRing R] (c0 δQ s4 y : R) :
    discTwoAtom (-c0 * y) 0 δQ ((s4 - y) * δQ) =
      c0 ^ 2 * δQ ^ 2 * y ^ 2 * (y - s4) ^ 2 - 4 * c0 * δQ ^ 3 * y := by
  simp only [discTwoAtom]
  ring

/-- **Section 3.2 Step 1 (Universal `R → ∞` Quartic Limit `U_1(ξ)`).**
    With normalized moments `ν = (λ δ e^2, δ e, δ, g3, g4)` and `η_m = e ν_{m+1} - ξ ν_m`,
    `discTwoAtom η_0 η_1 η_2 η_3` vanishes to order `e^2` with exact leading coefficient
    `U_1(ξ) = δ^4 ξ^2 ((4λ - 3) ξ^2 + 2ξ - 3)`, completely independent of `m`, `g3`, `g4`. -/
theorem universal_U1_limit {R : Type*} [CommRing R] (lam δ g3 g4 ξ : R) :
    ∃ q3 q4 q5 q6 : R, ∀ e : R,
      discTwoAtom
        (e * (δ * e) - ξ * (lam * δ * e ^ 2))
        (e * δ - ξ * (δ * e))
        (e * g3 - ξ * δ)
        (e * g4 - ξ * g3) =
      e ^ 2 * (δ ^ 4 * ξ ^ 2 * ((4 * lam - 3) * ξ ^ 2 + 2 * ξ - 3))
        + e ^ 3 * q3 + e ^ 4 * q4 + e ^ 5 * q5 + e ^ 6 * q6 := by
  refine ⟨
    -2 * δ ^ 3 * g3 * ξ * (3 * lam * ξ ^ 3 + 3 * lam * ξ ^ 2 - 2 * ξ ^ 3 - 3 * ξ - 1),
    δ ^ 2 * (6 * δ * g4 * lam * ξ ^ 3 - 6 * δ * g4 * lam * ξ ^ 2 - 4 * δ * g4 * ξ ^ 3
      + 6 * δ * g4 * ξ ^ 2 - 6 * δ * g4 * ξ + 4 * δ * g4
      + g3 ^ 2 * lam ^ 2 * ξ ^ 4 + 4 * g3 ^ 2 * lam * ξ ^ 3 + 6 * g3 ^ 2 * lam * ξ ^ 2
      - 8 * g3 ^ 2 * ξ ^ 2 - 3 * g3 ^ 2),
    -2 * δ * g3 * (lam * ξ - 1) * (δ * g4 * lam * ξ ^ 2 + 2 * δ * g4 * ξ - 3 * δ * g4 + 2 * g3 ^ 2),
    δ ^ 2 * g4 ^ 2 * (lam * ξ - 1) ^ 2,
    fun e => by simp only [discTwoAtom]; ring⟩

/-- The `S^1` angle parameter `z = (23 + 7 i √3) / 26` of the universal limit curve `U_1`
    at `r_1 = 5/4` (`λ = 21/25`). -/
noncomputable def zCenter : ℂ :=
  ((23 : ℂ) + 7 * Complex.I * (Real.sqrt 3 : ℂ)) / 26

/-- Its complex conjugate `z̄ = (23 - 7 i √3) / 26`. -/
noncomputable def zCenterConj : ℂ :=
  ((23 : ℂ) - 7 * Complex.I * (Real.sqrt 3 : ℂ)) / 26

private lemma zCenter_mul_conj : zCenter * zCenterConj = 1 := by
  unfold zCenter zCenterConj
  have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hnum :
      ((23 : ℂ) + 7 * Complex.I * (Real.sqrt 3 : ℂ)) *
        ((23 : ℂ) - 7 * Complex.I * (Real.sqrt 3 : ℂ)) = 676 := by
    calc
      ((23 : ℂ) + 7 * Complex.I * (Real.sqrt 3 : ℂ)) *
          ((23 : ℂ) - 7 * Complex.I * (Real.sqrt 3 : ℂ))
        = 529 - 49 * Complex.I ^ 2 * ((Real.sqrt 3 : ℂ)) ^ 2 := by ring
      _ = 529 - 49 * (-1) * 3 := by rw [hI, hsq]
      _ = 676 := by norm_num
  calc
    zCenter * zCenterConj
      = (((23 : ℂ) + 7 * Complex.I * (Real.sqrt 3 : ℂ)) *
          ((23 : ℂ) - 7 * Complex.I * (Real.sqrt 3 : ℂ))) / 676 := by
          unfold zCenter zCenterConj; ring
    _ = 676 / 676 := by rw [hnum]
    _ = 1 := by norm_num

private lemma zCenter_add_conj : zCenter + zCenterConj = (23 : ℂ) / 13 := by
  unfold zCenter zCenterConj
  ring

/-- **Section 3.2 Step 3 (Unit Circle Identity).**
    `zCenter` lies on the unit circle: `Complex.normSq zCenter = 1`. -/
theorem z_center_norm_sq : Complex.normSq zCenter = 1 := by
  have hstar : starRingEnd ℂ zCenter = zCenterConj := by
    unfold zCenter zCenterConj
    simp [map_div₀, map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hmul := Complex.mul_conj zCenter
  rw [hstar, zCenter_mul_conj] at hmul
  exact_mod_cast hmul.symm

/-- Integer Lucas-type sequence `a_n = 13^n (z^n + z̄^n)` satisfying
    `a_0 = 2`, `a_1 = 23`, `a_{n+2} = 23 a_{n+1} - 169 a_n`. -/
def aSeq : ℕ → ℤ
  | 0 => 2
  | 1 => 23
  | n + 2 => 23 * aSeq (n + 1) - 169 * aSeq n

private lemma zCenter_pow_add_conj_pow (n : ℕ) :
    zCenter ^ n + zCenterConj ^ n = (aSeq n : ℂ) / (13 : ℂ) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [aSeq]
      norm_num
    | 1 =>
      simpa [aSeq] using zCenter_add_conj
    | k + 2 =>
      have hk1 := ih (k + 1) (by omega)
      have hk0 := ih k (by omega)
      have hrec :
          zCenter ^ (k + 2) + zCenterConj ^ (k + 2) =
            (zCenter + zCenterConj) * (zCenter ^ (k + 1) + zCenterConj ^ (k + 1))
              - (zCenter * zCenterConj) * (zCenter ^ k + zCenterConj ^ k) := by
        ring
      rw [hrec, zCenter_add_conj, zCenter_mul_conj, hk1, hk0]
      simp only [aSeq, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      have h13 : (13 : ℂ) ≠ 0 := by norm_num
      field_simp [h13]
      ring

private lemma aSeq_mod_13_nonzero (n : ℕ) :
    1 ≤ aSeq (n + 1) % 13 ∧ aSeq (n + 1) % 13 ≤ 12 := by
  induction n with
  | zero =>
    simp [aSeq]
  | succ k ih =>
    have hmod : aSeq (k + 2) % 13 = (23 * (aSeq (k + 1) % 13)) % 13 := by
      simp only [aSeq]
      have h169 : (169 : ℤ) * aSeq k = 13 * (13 * aSeq k) := by ring
      rw [h169]
      omega
    rw [hmod]
    omega

/-- **Section 3.2 Step 3 (Unconditional Non-Torsion of `zCenter`).**
    `z = (23 + 7 i √3)/26` is not a root of unity: `z^n ≠ 1` for every `n ≥ 1`.
    In particular, its order exceeds 12 (and is infinite), proving the non-torsion
    margin on the universal limit curve `U_1`. -/
theorem z_center_not_root_of_unity {n : ℕ} (hn : 1 ≤ n) :
    zCenter ^ n ≠ 1 := by
  intro hzn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hprod : zCenter ^ (k + 1) * zCenterConj ^ (k + 1) = 1 := by
    rw [← mul_pow, zCenter_mul_conj, one_pow]
  rw [hzn, one_mul] at hprod
  have hsum := zCenter_pow_add_conj_pow (k + 1)
  rw [hzn, hprod] at hsum
  have h13_ne : ((13 : ℂ) ^ (k + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hceq : (aSeq (k + 1) : ℂ) = (2 * 13 ^ (k + 1) : ℤ) := by
    have h1 : (2 : ℂ) = (aSeq (k + 1) : ℂ) / (13 : ℂ) ^ (k + 1) := by
      simpa [one_add_one_eq_two] using hsum
    have h2 : (aSeq (k + 1) : ℂ) = 2 * (13 : ℂ) ^ (k + 1) := by
      exact (eq_div_iff h13_ne).mp h1 |>.symm
    simpa using h2
  have hzeq : aSeq (k + 1) = 2 * (13 : ℤ) ^ (k + 1) := Int.cast_injective hceq
  have hdiv : aSeq (k + 1) % 13 = 0 := by
    rw [hzeq, pow_succ]
    omega
  have hne := (aSeq_mod_13_nonzero k).1
  omega

/-- **Section 3.1 (Base `k = 2` Moment Realization at `u = -4`).**
    At `u = -4`, the first five target moments are `μ_0 = 2, μ_1 = 4, μ_2 = 24,
    μ_3 = 144, μ_4 = 4256/5`. The 2-node configuration `(t_1, t_2) = (0, 6)` with
    weights `(w_1, w_2) = (4/3, 2/3)` matches `μ_0, μ_1, μ_2, μ_3` exactly and misses
    `μ_4` (giving non-vanishing leading error `-1/2 x^8`). -/
theorem base_k2_moments :
    ((4 : ℚ) / 3 * 0 ^ 0 + (2 : ℚ) / 3 * 6 ^ 0 = 2) ∧
    ((4 : ℚ) / 3 * 0 ^ 1 + (2 : ℚ) / 3 * 6 ^ 1 = 4) ∧
    ((4 : ℚ) / 3 * 0 ^ 2 + (2 : ℚ) / 3 * 6 ^ 2 = 24) ∧
    ((4 : ℚ) / 3 * 0 ^ 3 + (2 : ℚ) / 3 * 6 ^ 3 = 144) ∧
    ((4 : ℚ) / 3 * 0 ^ 4 + (2 : ℚ) / 3 * 6 ^ 4 ≠ 4256 / 5) := by
  norm_num

end SumOfSquareRoots
