import Conjectures.KPStable

/-! The growth check is the third instance of the same decoder used
for the original inequalities and the sharp upper constant. -/
namespace KPGrowthWide
open KPFinite.Window (growth)

abbrev N := growth.N
abbrev bits := growth.bits
abbrev coeff := growth.coeff

/-- The numerators and denominators come from the lower and upper
models at the previous and current indices. Both tests are integral. -/
def step (n fp bp gp ap fq bq gq aq : ℕ) : Bool :=
  decide (0 < fp ∧ 0 < fq ∧
    100 * n^2 * (ap * gq) + gq * fp < 100 * n^2 * (bq * fp) ∧
    n^2 * (aq * gp) < n^2 * (bp * fq) + 20 * (fq * gp))

def increases (f b u c : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ N →
    step n (coeff f (n-1)) (coeff b (n-1)) (coeff u (n-1)) (coeff c (n-1))
      (coeff f n) (coeff b n) (coeff u n) (coeff c n) = true

end KPGrowthWide
