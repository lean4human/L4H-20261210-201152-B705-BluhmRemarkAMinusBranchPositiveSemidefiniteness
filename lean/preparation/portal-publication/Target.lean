import Mathlib

/-- The minus-sign root from the proof of Theorem A.1, pp. 54–55. -/
noncomputable def bluhmC6MinusBeta (θ : ℝ) : ℝ :=
  let r := Real.sqrt 3
  let η₁ := 12 + 7 * r
  let η₂ := 54 + 31 * r
  let ζ₁ := 12 * (2 + r) * Real.sin θ - 4 * r
  let ζ₂ := Real.sqrt 6 * Real.sqrt
    (8 * η₁ * Real.sin θ + 6 * η₁ * Real.sin (2 * θ) +
      6 * η₂ * Real.cos θ + 6 * (2 + r) * Real.cos (2 * θ) + 181 * r + 318)
  let ζ₃ := -(6 * Real.sin θ) + 12 * (2 + r) * Real.cos θ + 14 * r + 21
  (ζ₁ - ζ₂) / ζ₃

/-- The real symmetric matrix C₆,₋ printed on p. 55, with α evaluated at β₋. -/
noncomputable def bluhmC6Minus (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let r := Real.sqrt 3
  let β := bluhmC6MinusBeta θ
  let α := 2 / (6 + 4 * r + r * β ^ 2)
  let offDiagonal := -(Real.sin θ) + 2 * α * β + 2 / r - 1
  (1 / 2 : ℝ) •
    !![-(Real.cos θ) + 2 * α + 1, offDiagonal;
       offDiagonal, Real.cos θ + 2 * α * β ^ 2 - 1]

/-- Bluhm, Evert, Klep, Magron and Nechita, arXiv:2512.17706v1,
Remark A.2, first sentence, p. 57. -/
def wishpool_target_prop : Prop :=
  ∀ θ ∈ Set.Icc (Real.pi / 8) (Real.pi / 2), (bluhmC6Minus θ).PosSemidef
