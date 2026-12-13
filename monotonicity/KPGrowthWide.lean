import Conjectures.KPStable

/-! The growth check is the third instance of the same decoder used
for the original inequalities and the sharp upper constant. -/
namespace KPGrowthWide
open KPFinite.Window (growth)

abbrev N := growth.N
abbrev bits := growth.bits
abbrev coeff := growth.coeff

/-- The numerators and denominators come from the lower and upper
models at the previous and current indices. The two extremizers are evaluated
separately from the narrow certificate. All other tests are strict. -/
def step (m n fp bp gp ap fq bq gq aq : ℕ) : Bool :=
  decide ((m = 4 ∧ (n = 5 ∨ n = 6)) ∨
    (0 < fp ∧ 0 < fq ∧
     42 * n^2 * (ap * gq) + 25 * (gq * fp) < 42 * n^2 * (bq * fp) ∧
     133 * n^2 * (aq * gp) < 133 * n^2 * (bp * fq) + 480 * (fq * gp)))

def increases (m f b u c : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ N →
    step m n (coeff f (n-1)) (coeff b (n-1)) (coeff u (n-1)) (coeff c (n-1))
      (coeff f n) (coeff b n) (coeff u n) (coeff c n) = true

end KPGrowthWide
