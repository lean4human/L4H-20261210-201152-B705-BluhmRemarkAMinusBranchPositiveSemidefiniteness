import Target

private theorem Bluhm.beta_endpoint :
    bluhmC6MinusBeta (Real.pi / 2) =
      (24 + 8 * Real.sqrt 3 - Real.sqrt 6 * Real.sqrt (402 + 231 * Real.sqrt 3)) /
        (15 + 14 * Real.sqrt 3) := by
  unfold bluhmC6MinusBeta
  rw [show 2 * (Real.pi / 2) = Real.pi by ring]
  rw [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi, Real.cos_pi]
  dsimp only
  have radicand :
      8 * (12 + 7 * Real.sqrt 3) * 1 + 6 * (12 + 7 * Real.sqrt 3) * 0 +
        6 * (54 + 31 * Real.sqrt 3) * 0 + 6 * (2 + Real.sqrt 3) * (-1) +
        181 * Real.sqrt 3 + 318 = 402 + 231 * Real.sqrt 3 := by ring
  rw [radicand]
  ring

private theorem Bluhm.beta_endpoint_bounds :
    -1 < bluhmC6MinusBeta (Real.pi / 2) ∧ bluhmC6MinusBeta (Real.pi / 2) < 0 := by
  rw [Bluhm.beta_endpoint]
  have h₃ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have lo₃ : (17 : ℝ) / 10 < Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3]
  have hi₃ : Real.sqrt 3 < (19 : ℝ) / 10 := by
    nlinarith [sq_nonneg (Real.sqrt 3 - 19 / 10)]
  have h₆ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have lo₆ : (2 : ℝ) < Real.sqrt 6 := by
    nlinarith [Real.sqrt_nonneg 6]
  have hi₆ : Real.sqrt 6 < (5 : ℝ) / 2 := by
    nlinarith [sq_nonneg (Real.sqrt 6 - 5 / 2)]
  have radicand : 0 ≤ 402 + 231 * Real.sqrt 3 := by positivity
  have hroot := Real.sq_sqrt radicand
  have loRoot : (20 : ℝ) < Real.sqrt (402 + 231 * Real.sqrt 3) := by
    nlinarith [Real.sqrt_nonneg (402 + 231 * Real.sqrt 3)]
  have hiRoot : Real.sqrt (402 + 231 * Real.sqrt 3) < 29 := by
    nlinarith [sq_nonneg (Real.sqrt (402 + 231 * Real.sqrt 3) - 29)]
  have loProd : 40 < Real.sqrt 6 * Real.sqrt (402 + 231 * Real.sqrt 3) := by
    nlinarith [mul_pos (sub_pos.mpr lo₆) (sub_pos.mpr loRoot)]
  have hiProd : Real.sqrt 6 * Real.sqrt (402 + 231 * Real.sqrt 3) < 145 / 2 := by
    have h := mul_lt_mul hi₆ hiRoot.le (show 0 < Real.sqrt (402 + 231 * Real.sqrt 3) by linarith)
      (show 0 ≤ (5 : ℝ) / 2 by norm_num)
    linarith
  have hden : 0 < 15 + 14 * Real.sqrt 3 := by positivity
  constructor
  · apply (lt_div_iff₀ hden).2
    linarith
  · apply (div_lt_iff₀ hden).2
    linarith

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hθ : Real.pi / 2 ∈ Set.Icc (Real.pi / 8) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hdiag : 0 ≤ bluhmC6Minus (Real.pi / 2) 1 1 := (h _ hθ).diag_nonneg
  let β := bluhmC6MinusBeta (Real.pi / 2)
  obtain ⟨hβlo, hβhi⟩ := Bluhm.beta_endpoint_bounds
  have hβsq : β ^ 2 < 1 := by
    change -1 < β at hβlo
    change β < 0 at hβhi
    nlinarith [mul_pos (show 0 < 1 + β by linarith) (show 0 < 1 - β by linarith)]
  have hden : 0 < 6 + 4 * Real.sqrt 3 + Real.sqrt 3 * β ^ 2 := by positivity
  have hratio : 4 * β ^ 2 / (6 + 4 * Real.sqrt 3 + Real.sqrt 3 * β ^ 2) < 1 := by
    apply (div_lt_iff₀ hden).2
    nlinarith [Real.sqrt_nonneg 3, mul_nonneg (Real.sqrt_nonneg 3) (sq_nonneg β)]
  change 0 ≤ (1 / 2 : ℝ) *
    (Real.cos (Real.pi / 2) + 2 * (2 / (6 + 4 * Real.sqrt 3 + Real.sqrt 3 * β ^ 2)) *
      β ^ 2 - 1) at hdiag
  rw [Real.cos_pi_div_two] at hdiag
  apply (not_lt_of_ge hdiag)
  have halg :
      2 * (2 / (6 + 4 * Real.sqrt 3 + Real.sqrt 3 * β ^ 2)) * β ^ 2 =
        4 * β ^ 2 / (6 + 4 * Real.sqrt 3 + Real.sqrt 3 * β ^ 2) := by ring
  rw [halg]
  linarith
