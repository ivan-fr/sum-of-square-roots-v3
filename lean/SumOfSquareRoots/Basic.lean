import Mathlib

namespace SumOfSquareRoots

/-- Separation between two sums of 2 square roots of natural numbers. -/
noncomputable def diff2 (a1 a2 b1 b2 : ℕ) : ℝ :=
  |(Real.sqrt a1 + Real.sqrt a2) - (Real.sqrt b1 + Real.sqrt b2)|

/-- Separation between two sums of 3 square roots of natural numbers. -/
noncomputable def diff3 (a1 a2 a3 b1 b2 b3 : ℕ) : ℝ :=
  |(Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3) -
   (Real.sqrt b1 + Real.sqrt b2 + Real.sqrt b3)|

/-- Separation between two sums of 4 square roots of natural numbers. -/
noncomputable def diff4 (a1 a2 a3 a4 b1 b2 b3 b4 : ℕ) : ℝ :=
  |(Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 + Real.sqrt a4) -
   (Real.sqrt b1 + Real.sqrt b2 + Real.sqrt b3 + Real.sqrt b4)|

/-- Separation between two sums of 5 square roots of natural numbers. -/
noncomputable def diff5 (a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : ℕ) : ℝ :=
  |(Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 + Real.sqrt a4 + Real.sqrt a5) -
   (Real.sqrt b1 + Real.sqrt b2 + Real.sqrt b3 + Real.sqrt b4 + Real.sqrt b5)|

/-- Degree-6 Taylor polynomial of `sqrt (1 + t)` around `t = 0`. -/
noncomputable def T6 (t : ℝ) : ℝ :=
  1 + (1 / 2 : ℝ) * t - (1 / 8 : ℝ) * t ^ 2 + (1 / 16 : ℝ) * t ^ 3
    - (5 / 128 : ℝ) * t ^ 4 + (7 / 256 : ℝ) * t ^ 5 - (21 / 1024 : ℝ) * t ^ 6

/-- Degree-8 Taylor polynomial of `sqrt (1 + t)` around `t = 0`. -/
noncomputable def T8 (t : ℝ) : ℝ :=
  1 + (1 / 2 : ℝ) * t - (1 / 8 : ℝ) * t ^ 2 + (1 / 16 : ℝ) * t ^ 3
    - (5 / 128 : ℝ) * t ^ 4 + (7 / 256 : ℝ) * t ^ 5 - (21 / 1024 : ℝ) * t ^ 6
    + (33 / 2048 : ℝ) * t ^ 7 - (429 / 32768 : ℝ) * t ^ 8

/-- Degree-10 Taylor polynomial of `sqrt (1 + t)` around `t = 0`. -/
noncomputable def T10 (t : ℝ) : ℝ :=
  1 + (1 / 2 : ℝ) * t - (1 / 8 : ℝ) * t ^ 2 + (1 / 16 : ℝ) * t ^ 3
    - (5 / 128 : ℝ) * t ^ 4 + (7 / 256 : ℝ) * t ^ 5 - (21 / 1024 : ℝ) * t ^ 6
    + (33 / 2048 : ℝ) * t ^ 7 - (429 / 32768 : ℝ) * t ^ 8
    + (715 / 65536 : ℝ) * t ^ 9 - (2431 / 262144 : ℝ) * t ^ 10

/-- Elementary polynomial enclosure for `sqrt (1 + t)` on `|t| ≤ 1/4`:
    `|sqrt (1 + t) - T6 t| ≤ (1 / 10) * |t| ^ 7`.
    Proved purely by squaring and algebraic factorization (zero calculus). -/
lemma sqrt_one_add_approx {t : ℝ} (ht : |t| ≤ 1 / 4) :
    |Real.sqrt (1 + t) - T6 t| ≤ (1 / 10 : ℝ) * |t| ^ 7 := by
  have ht_lo : -(1 / 4 : ℝ) ≤ t := (abs_le.mp ht).1
  have ht_hi : t ≤ 1 / 4 := (abs_le.mp ht).2
  have h1t : 0 ≤ 1 + t := by linarith
  have hsq_id : T6 t ^ 2 - (1 + t) =
      t ^ 7 * (441 * t ^ 5 - 1176 * t ^ 4 + 2464 * t ^ 3
        - 4928 * t ^ 2 + 10560 * t - 33792) / 1048576 := by
    unfold T6; ring
  have hR_bound : |441 * t ^ 5 - 1176 * t ^ 4 + 2464 * t ^ 3
      - 4928 * t ^ 2 + 10560 * t - 33792| ≤ 40000 := by
    have h2 : |t| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [abs_nonneg t]
    have h3 : |t| ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := by nlinarith [abs_nonneg t]
    have h4 : |t| ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := by nlinarith [abs_nonneg t]
    have h5 : |t| ^ 5 ≤ (1 / 4 : ℝ) ^ 5 := by nlinarith [abs_nonneg t]
    have htri : |441 * t ^ 5 - 1176 * t ^ 4 + 2464 * t ^ 3
        - 4928 * t ^ 2 + 10560 * t - 33792| ≤
        441 * |t| ^ 5 + 1176 * |t| ^ 4 + 2464 * |t| ^ 3
        + 4928 * |t| ^ 2 + 10560 * |t| + 33792 := by
      have ha1 := abs_sub (441 * t ^ 5 - 1176 * t ^ 4 + 2464 * t ^ 3 - 4928 * t ^ 2 + 10560 * t) 33792
      have ha2 := abs_add_le (441 * t ^ 5 - 1176 * t ^ 4 + 2464 * t ^ 3 - 4928 * t ^ 2) (10560 * t)
      have ha3 := abs_sub (441 * t ^ 5 - 1176 * t ^ 4 + 2464 * t ^ 3) (4928 * t ^ 2)
      have ha4 := abs_add_le (441 * t ^ 5 - 1176 * t ^ 4) (2464 * t ^ 3)
      have ha5 := abs_sub (441 * t ^ 5) (1176 * t ^ 4)
      simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 441),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1176),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2464),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4928),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10560),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 33792)] at ha1 ha2 ha3 ha4 ha5
      linarith
    linarith
  have hT6_lo : (3 / 4 : ℝ) ≤ T6 t := by
    unfold T6
    have h2 : t ^ 2 ≤ 1 / 16 := by nlinarith
    have h3_lo : -(1 / 64 : ℝ) ≤ t ^ 3 := by
      have : |t ^ 3| ≤ 1 / 64 := by
        rw [abs_pow]
        calc |t| ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg t) ht 3
          _ = 1 / 64 := by norm_num
      exact (abs_le.mp this).1
    have h4 : t ^ 4 ≤ 1 / 256 := by nlinarith [sq_nonneg t]
    have h5_lo : -(1 / 1024 : ℝ) ≤ t ^ 5 := by
      have : |t ^ 5| ≤ 1 / 1024 := by
        rw [abs_pow]
        calc |t| ^ 5 ≤ (1 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ (abs_nonneg t) ht 5
          _ = 1 / 1024 := by norm_num
      exact (abs_le.mp this).1
    have h6 : t ^ 6 ≤ 1 / 4096 := by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
    nlinarith
  have hsqrt_lo : (3 / 4 : ℝ) ≤ Real.sqrt (1 + t) := by
    rw [Real.le_sqrt (by norm_num) h1t]; linarith
  have hsum_lo : (3 / 2 : ℝ) ≤ Real.sqrt (1 + t) + T6 t := by linarith
  have hdiff_sq : |Real.sqrt (1 + t) - T6 t| * (Real.sqrt (1 + t) + T6 t) =
      |T6 t ^ 2 - (1 + t)| := by
    have hpos : 0 ≤ Real.sqrt (1 + t) + T6 t := by linarith
    rw [← abs_of_nonneg hpos, ← abs_mul]
    have h1 : (Real.sqrt (1 + t) - T6 t) * (Real.sqrt (1 + t) + T6 t) =
        -(T6 t ^ 2 - (1 + t)) := by
      nlinarith [Real.sq_sqrt h1t]
    rw [h1, abs_neg]
  have habs_rem : |T6 t ^ 2 - (1 + t)| ≤ (40000 / 1048576 : ℝ) * |t| ^ 7 := by
    rw [hsq_id, abs_div, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1048576)]
    have h7 : 0 ≤ |t| ^ 7 := pow_nonneg (abs_nonneg t) 7
    nlinarith
  nlinarith [abs_nonneg (Real.sqrt (1 + t) - T6 t), pow_nonneg (abs_nonneg t) 7]

/-- Degree-8 elementary polynomial enclosure for `sqrt (1 + t)` on `|t| ≤ 1/4`:
    `|sqrt (1 + t) - T8 t| ≤ (1 / 50) * |t| ^ 9`.
    Proved purely by squaring and algebraic factorization (zero calculus). -/
lemma sqrt_one_add_approx8 {t : ℝ} (ht : |t| ≤ 1 / 4) :
    |Real.sqrt (1 + t) - T8 t| ≤ (1 / 50 : ℝ) * |t| ^ 9 := by
  have ht_lo : -(1 / 4 : ℝ) ≤ t := (abs_le.mp ht).1
  have ht_hi : t ≤ 1 / 4 := (abs_le.mp ht).2
  have h1t : 0 ≤ 1 + t := by linarith
  have hsq_id : T8 t ^ 2 - (1 + t) =
      t ^ 9 * (184041 * t ^ 7 - 453024 * t ^ 6 + 855360 * t ^ 5 - 1478400 * t ^ 4
        + 2496000 * t ^ 3 - 4313088 * t ^ 2 + 8200192 * t - 23429120) / 1073741824 := by
    unfold T8; ring
  have hp2 : |t| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hp3 : |t| ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg t) ht 3
  have hp4 : |t| ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ (abs_nonneg t) ht 4
  have hp5 : |t| ^ 5 ≤ (1 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ (abs_nonneg t) ht 5
  have hp6 : |t| ^ 6 ≤ (1 / 4 : ℝ) ^ 6 := pow_le_pow_left₀ (abs_nonneg t) ht 6
  have hp7 : |t| ^ 7 ≤ (1 / 4 : ℝ) ^ 7 := pow_le_pow_left₀ (abs_nonneg t) ht 7
  have hp8 : |t| ^ 8 ≤ (1 / 4 : ℝ) ^ 8 := pow_le_pow_left₀ (abs_nonneg t) ht 8
  have hR_bound : |184041 * t ^ 7 - 453024 * t ^ 6 + 855360 * t ^ 5 - 1478400 * t ^ 4
      + 2496000 * t ^ 3 - 4313088 * t ^ 2 + 8200192 * t - 23429120| ≤ 30000000 := by
    have htri : |184041 * t ^ 7 - 453024 * t ^ 6 + 855360 * t ^ 5 - 1478400 * t ^ 4
        + 2496000 * t ^ 3 - 4313088 * t ^ 2 + 8200192 * t - 23429120| ≤
        184041 * |t| ^ 7 + 453024 * |t| ^ 6 + 855360 * |t| ^ 5 + 1478400 * |t| ^ 4
        + 2496000 * |t| ^ 3 + 4313088 * |t| ^ 2 + 8200192 * |t| + 23429120 := by
      have ha1 := abs_sub (184041 * t ^ 7 - 453024 * t ^ 6 + 855360 * t ^ 5 - 1478400 * t ^ 4
        + 2496000 * t ^ 3 - 4313088 * t ^ 2 + 8200192 * t) 23429120
      have ha2 := abs_add_le (184041 * t ^ 7 - 453024 * t ^ 6 + 855360 * t ^ 5 - 1478400 * t ^ 4
        + 2496000 * t ^ 3 - 4313088 * t ^ 2) (8200192 * t)
      have ha3 := abs_sub (184041 * t ^ 7 - 453024 * t ^ 6 + 855360 * t ^ 5 - 1478400 * t ^ 4
        + 2496000 * t ^ 3) (4313088 * t ^ 2)
      have ha4 := abs_add_le (184041 * t ^ 7 - 453024 * t ^ 6 + 855360 * t ^ 5 - 1478400 * t ^ 4)
        (2496000 * t ^ 3)
      have ha5 := abs_sub (184041 * t ^ 7 - 453024 * t ^ 6 + 855360 * t ^ 5) (1478400 * t ^ 4)
      have ha6 := abs_add_le (184041 * t ^ 7 - 453024 * t ^ 6) (855360 * t ^ 5)
      have ha7 := abs_sub (184041 * t ^ 7) (453024 * t ^ 6)
      simp only [abs_mul, abs_pow,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 184041),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 453024),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 855360),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1478400),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2496000),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4313088),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8200192),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 23429120)] at ha1 ha2 ha3 ha4 ha5 ha6 ha7
      linarith
    linarith
  have hT8_lo : (3 / 4 : ℝ) ≤ T8 t := by
    have hT8_eq : T8 t = T6 t + (33 / 2048 : ℝ) * t ^ 7 - (429 / 32768 : ℝ) * t ^ 8 := by
      unfold T8 T6; ring
    have h7_lo : -(1 / 4 : ℝ) ^ 7 ≤ t ^ 7 := by
      have : |t ^ 7| ≤ (1 / 4 : ℝ) ^ 7 := by rw [abs_pow]; exact hp7
      exact (abs_le.mp this).1
    have h8_hi : t ^ 8 ≤ (1 / 4 : ℝ) ^ 8 := by
      have : |t ^ 8| ≤ (1 / 4 : ℝ) ^ 8 := by rw [abs_pow]; exact hp8
      exact (abs_le.mp this).2
    have hT6_lo : (4 / 5 : ℝ) ≤ T6 t := by
      unfold T6
      have h2 : t ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        have : |t ^ 2| ≤ (1 / 4 : ℝ) ^ 2 := by rw [abs_pow]; exact hp2
        exact (abs_le.mp this).2
      have h3 : -(1 / 4 : ℝ) ^ 3 ≤ t ^ 3 := by
        have : |t ^ 3| ≤ (1 / 4 : ℝ) ^ 3 := by rw [abs_pow]; exact hp3
        exact (abs_le.mp this).1
      have h4 : t ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := by
        have : |t ^ 4| ≤ (1 / 4 : ℝ) ^ 4 := by rw [abs_pow]; exact hp4
        exact (abs_le.mp this).2
      have h5 : -(1 / 4 : ℝ) ^ 5 ≤ t ^ 5 := by
        have : |t ^ 5| ≤ (1 / 4 : ℝ) ^ 5 := by rw [abs_pow]; exact hp5
        exact (abs_le.mp this).1
      have h6 : t ^ 6 ≤ (1 / 4 : ℝ) ^ 6 := by
        have : |t ^ 6| ≤ (1 / 4 : ℝ) ^ 6 := by rw [abs_pow]; exact hp6
        exact (abs_le.mp this).2
      linarith
    linarith
  have hsqrt_lo : (3 / 4 : ℝ) ≤ Real.sqrt (1 + t) := by
    rw [Real.le_sqrt (by norm_num) h1t]; linarith
  have hsum_lo : (3 / 2 : ℝ) ≤ Real.sqrt (1 + t) + T8 t := by linarith
  have hdiff_sq : |Real.sqrt (1 + t) - T8 t| * (Real.sqrt (1 + t) + T8 t) =
      |T8 t ^ 2 - (1 + t)| := by
    have hpos : 0 ≤ Real.sqrt (1 + t) + T8 t := by linarith
    rw [← abs_of_nonneg hpos, ← abs_mul]
    have h1 : (Real.sqrt (1 + t) - T8 t) * (Real.sqrt (1 + t) + T8 t) =
        -(T8 t ^ 2 - (1 + t)) := by
      nlinarith [Real.sq_sqrt h1t]
    rw [h1, abs_neg]
  have habs_rem : |T8 t ^ 2 - (1 + t)| ≤ (30000000 / 1073741824 : ℝ) * |t| ^ 9 := by
    rw [hsq_id, abs_div, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1073741824)]
    have h9 : 0 ≤ |t| ^ 9 := pow_nonneg (abs_nonneg t) 9
    nlinarith
  nlinarith [abs_nonneg (Real.sqrt (1 + t) - T8 t), pow_nonneg (abs_nonneg t) 9]

/-- Degree-10 elementary polynomial enclosure for `sqrt (1 + t)` on `|t| ≤ 1/4`:
    `|sqrt (1 + t) - T10 t| ≤ (1 / 50) * |t| ^ 11`.
    Proved purely by squaring and algebraic factorization (zero calculus). -/
lemma sqrt_one_add_approx10 {t : ℝ} (ht : |t| ≤ 1 / 4) :
    |Real.sqrt (1 + t) - T10 t| ≤ (1 / 50 : ℝ) * |t| ^ 11 := by
  have ht_lo : -(1 / 4 : ℝ) ≤ t := (abs_le.mp ht).1
  have ht_hi : t ≤ 1 / 4 := (abs_le.mp ht).2
  have h1t : 0 ≤ 1 + t := by linarith
  have hsq_id : T10 t ^ 2 - (1 + t) =
      t ^ 11 * (5909761 * t ^ 9 - 13905320 * t ^ 8 + 24865984 * t ^ 7 - 40168128 * t ^ 6
        + 62078016 * t ^ 5 - 94595072 * t ^ 4 + 145530880 * t ^ 3 - 232849408 * t ^ 2
        + 412778496 * t - 1100742656) / 68719476736 := by
    unfold T10; ring
  have hp : ∀ k : ℕ, |t| ^ k ≤ (1 / 4 : ℝ) ^ k := fun k =>
    pow_le_pow_left₀ (abs_nonneg t) ht k
  have hR_bound : |5909761 * t ^ 9 - 13905320 * t ^ 8 + 24865984 * t ^ 7 - 40168128 * t ^ 6
      + 62078016 * t ^ 5 - 94595072 * t ^ 4 + 145530880 * t ^ 3 - 232849408 * t ^ 2
      + 412778496 * t - 1100742656| ≤ 1500000000 := by
    have htri : |5909761 * t ^ 9 - 13905320 * t ^ 8 + 24865984 * t ^ 7 - 40168128 * t ^ 6
        + 62078016 * t ^ 5 - 94595072 * t ^ 4 + 145530880 * t ^ 3 - 232849408 * t ^ 2
        + 412778496 * t - 1100742656| ≤
        5909761 * |t| ^ 9 + 13905320 * |t| ^ 8 + 24865984 * |t| ^ 7 + 40168128 * |t| ^ 6
        + 62078016 * |t| ^ 5 + 94595072 * |t| ^ 4 + 145530880 * |t| ^ 3 + 232849408 * |t| ^ 2
        + 412778496 * |t| + 1100742656 := by
      have ha1 := abs_sub (5909761 * t ^ 9 - 13905320 * t ^ 8 + 24865984 * t ^ 7 - 40168128 * t ^ 6
        + 62078016 * t ^ 5 - 94595072 * t ^ 4 + 145530880 * t ^ 3 - 232849408 * t ^ 2 + 412778496 * t) 1100742656
      have ha2 := abs_add_le (5909761 * t ^ 9 - 13905320 * t ^ 8 + 24865984 * t ^ 7 - 40168128 * t ^ 6
        + 62078016 * t ^ 5 - 94595072 * t ^ 4 + 145530880 * t ^ 3 - 232849408 * t ^ 2) (412778496 * t)
      have ha3 := abs_sub (5909761 * t ^ 9 - 13905320 * t ^ 8 + 24865984 * t ^ 7 - 40168128 * t ^ 6
        + 62078016 * t ^ 5 - 94595072 * t ^ 4 + 145530880 * t ^ 3) (232849408 * t ^ 2)
      have ha4 := abs_add_le (5909761 * t ^ 9 - 13905320 * t ^ 8 + 24865984 * t ^ 7 - 40168128 * t ^ 6
        + 62078016 * t ^ 5 - 94595072 * t ^ 4) (145530880 * t ^ 3)
      have ha5 := abs_sub (5909761 * t ^ 9 - 13905320 * t ^ 8 + 24865984 * t ^ 7 - 40168128 * t ^ 6
        + 62078016 * t ^ 5) (94595072 * t ^ 4)
      have ha6 := abs_add_le (5909761 * t ^ 9 - 13905320 * t ^ 8 + 24865984 * t ^ 7 - 40168128 * t ^ 6) (62078016 * t ^ 5)
      have ha7 := abs_sub (5909761 * t ^ 9 - 13905320 * t ^ 8 + 24865984 * t ^ 7) (40168128 * t ^ 6)
      have ha8 := abs_add_le (5909761 * t ^ 9 - 13905320 * t ^ 8) (24865984 * t ^ 7)
      have ha9 := abs_sub (5909761 * t ^ 9) (13905320 * t ^ 8)
      simp only [abs_mul, abs_pow,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5909761),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 13905320),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 24865984),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 40168128),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 62078016),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 94595072),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 145530880),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 232849408),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 412778496),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1100742656)] at ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9
      linarith
    linarith [hp 1, hp 2, hp 3, hp 4, hp 5, hp 6, hp 7, hp 8, hp 9]
  have hT10_lo : (3 / 4 : ℝ) ≤ T10 t := by
    have hT10_eq : T10 t = T8 t + (715 / 65536 : ℝ) * t ^ 9 - (2431 / 262144 : ℝ) * t ^ 10 := by
      unfold T10 T8; ring
    have hT8_lo : (4 / 5 : ℝ) ≤ T8 t := by
      unfold T8
      have hb : ∀ k : ℕ, -(1 / 4 : ℝ) ^ k ≤ t ^ k ∧ t ^ k ≤ (1 / 4 : ℝ) ^ k := fun k => by
        have : |t ^ k| ≤ (1 / 4 : ℝ) ^ k := by rw [abs_pow]; exact hp k
        exact abs_le.mp this
      linarith [(hb 2).2, (hb 3).1, (hb 4).2, (hb 5).1, (hb 6).2, (hb 7).1, (hb 8).2]
    have h9 : -(1 / 4 : ℝ) ^ 9 ≤ t ^ 9 := (abs_le.mp (by rw [abs_pow]; exact hp 9)).1
    have h10 : t ^ 10 ≤ (1 / 4 : ℝ) ^ 10 := (abs_le.mp (by rw [abs_pow]; exact hp 10)).2
    linarith
  have hsqrt_lo : (3 / 4 : ℝ) ≤ Real.sqrt (1 + t) := by
    rw [Real.le_sqrt (by norm_num) h1t]; linarith
  have hsum_lo : (3 / 2 : ℝ) ≤ Real.sqrt (1 + t) + T10 t := by linarith
  have hdiff_sq : |Real.sqrt (1 + t) - T10 t| * (Real.sqrt (1 + t) + T10 t) =
      |T10 t ^ 2 - (1 + t)| := by
    have hpos : 0 ≤ Real.sqrt (1 + t) + T10 t := by linarith
    rw [← abs_of_nonneg hpos, ← abs_mul]
    have h1 : (Real.sqrt (1 + t) - T10 t) * (Real.sqrt (1 + t) + T10 t) =
        -(T10 t ^ 2 - (1 + t)) := by
      nlinarith [Real.sq_sqrt h1t]
    rw [h1, abs_neg]
  have habs_rem : |T10 t ^ 2 - (1 + t)| ≤ (1500000000 / 68719476736 : ℝ) * |t| ^ 11 := by
    rw [hsq_id, abs_div, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 68719476736)]
    have h11 : 0 ≤ |t| ^ 11 := pow_nonneg (abs_nonneg t) 11
    nlinarith
  nlinarith [abs_nonneg (Real.sqrt (1 + t) - T10 t), pow_nonneg (abs_nonneg t) 11]

end SumOfSquareRoots
