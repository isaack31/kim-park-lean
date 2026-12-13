import GrowthBand
import Sharp

/-! One additional evaluation below the inner radius. All bounds are
rational, including the two local endpoints for the squared height. -/
noncomputable section
namespace KimPark.Increment
open KimPark.Sharp KimPark.Sharp.Cert
set_option maxHeartbeats 3200000

def fits (t : Box) (i : Sample) (l v : ℚ) : Bool :=
  decide (0.471 ≤ l ∧ v ≤ 0.582 ∧ 0 < v ∧
    0.0111+l*grid t.out.u.v2/2 ≤ 100*(t.c-grid i.u.v0) ∧
    grid t.out.u.v0-t.c ≤ 0.018*v*
      (grid t.ac.l.v2/2-0.005*grid t.out.u.v3-0.000625*grid t.out.u.v4) ∧
    0.08*grid t.out.u.v2+v*grid t.out.u.v3/6 ≤ 100*(1-grid i.u.v1) ∧
    grid t.out.u.v1-1 ≤ 0.018*(0.20*(grid t.ac.l.v2-0.01*grid t.out.u.v3)+
      l*(grid t.ac.l.v3/6-grid t.out.u.v4/150)))

theorem profile (t : Box) (i : Sample) (l v : ℚ) {m k : ℕ} {f : Coeffs}
    (pr : PrefixOK m k f) (tabs : t.tables k f = true) (check : t.passes = true)
    (inner : i.ok k f (t.b*0.99) t.y t.Y = true) (ok : fits t i l v = true) :
    ∃ r η, Profile m r η := by
  have h := (t.sound pr tabs check).tests
  simp only [Box.tables,Bool.and_eq_true,and_assoc] at tabs
  obtain ⟨ec,ed,ac,_,_,out,_⟩ := tabs
  have c := exp_range ec
  have d := exp_range ed
  replace ac := sample pr c ac
  replace out := sample pr d out
  replace inner := sample pr d inner
  simp only [fits,decide_eq_true_eq,← Rat.cast_le (K := ℝ),← Rat.cast_lt (K := ℝ)] at ok
  push_cast at ok out inner
  obtain ⟨ll,vv,pv,ml,mh,sl,sh⟩ := ok
  have pl : 0 ≤ (l:ℝ) := by linarith
  have le := (grid_range.mp out.m2).2
  have he := (grid_range.mp out.m3).2
  have ue := (grid_range.mp out.m4).2
  have lx := (grid_range.mp ac.m2).1
  have ly := (grid_range.mp ac.m3).1
  apply profile_of_tests h ll vv pv
  · linarith only [ml,(grid_range.mp inner.m0).2,mul_le_mul_of_nonneg_left le pl]
  · linarith only [mh,(grid_range.mp out.m0).2,mul_le_mul_of_nonneg_left lx pv.le,
      mul_le_mul_of_nonneg_left he pv.le,mul_le_mul_of_nonneg_left ue pv.le]
  · linarith only [sl,(grid_range.mp inner.m1).2,le,mul_le_mul_of_nonneg_left he pv.le]
  · linarith only [sh,(grid_range.mp out.m1).2,lx,he,
      mul_le_mul_of_nonneg_left ly pl,mul_le_mul_of_nonneg_left ue pl]

end KimPark.Increment
