import BoxBridge
import Conjectures.KPEndpointExp

/-! One rational test for all nine rectangles. A box supplies only
integers and rational coordinates. The kernel checks each table against
the certified coefficients, then checks the one-sided comparisons. -/
noncomputable section
namespace KimPark.Sharp.Cert
open Real
set_option maxHeartbeats 3200000

def grid (n : ℕ) : ℚ := n / (D:ℚ)

lemma grid_range {l u : ℕ} {x : ℝ} :
    Range x l u ↔ (grid l : ℝ) ≤ x ∧ x ≤ (grid u : ℝ) := by
  simp only [grid, Rat.cast_div, Rat.cast_natCast, div_le_iff₀ Dpos, le_div_iff₀ Dpos, mul_comm x]
  exact ⟨fun h => ⟨h.lower,h.upper⟩,fun h => ⟨h.1,h.2⟩⟩

def expOK (y : ℚ) (x X : ℕ) : Bool :=
  decide (|y| ≤ 1 ∧ grid x ≤ Grid.taylor y 17 - Grid.error y ∧
    Grid.taylor y 17 + Grid.error y ≤ grid X ∧ grid X ≤ 2)

lemma exp_range {y : ℚ} {x X : ℕ} (h : expOK y x X = true) :
    Range (exp y) x X ∧ exp y ≤ 2 := by
  obtain ⟨p,l,u,b⟩ := of_decide_eq_true h
  have hi := Grid.exp_hi y _ p u
  exact ⟨grid_range.mpr ⟨Grid.exp_lo y _ p l,hi⟩,hi.trans (by exact_mod_cast b)⟩

structure Sample where
  a : ℕ
  table : Table
  l : Vec
  u : Vec

def Sample.ok (t : Sample) (k : ℕ) (f : Coeffs) (s : ℚ) (x X : ℕ) : Bool :=
  decide (s = grid t.a ∧ s ≤ 0.25) && valid k t.a x X f t.table t.l t.u

lemma sample {m k : ℕ} {f : Coeffs} {s : ℚ} {y : ℝ} {x X : ℕ} {t : Sample}
    (pr : PrefixOK m k f) (e : Range (exp y) x X ∧ exp y ≤ 2)
    (h : t.ok k f s x X = true) : Covers m s y t.l t.u := by
  simp only [Sample.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨rfl,q⟩,ok⟩ := h
  exact evaluate t.a t.table pr (by simp [grid]) (by simpa using (Rat.cast_le (K := ℝ)).mpr q) e.1 e.2 ok

structure Box where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  x : ℕ
  X : ℕ
  y : ℕ
  Y : ℕ
  ac : Sample
  bc : Sample
  ad : Sample
  out : Sample
  big : Sample
  sqr : Sample
  u : Sample
  v : Sample
  small : Sample
  off : Sample
  far : Sample
  near : Sample

namespace Box
variable (t : Box)

/-- The twelve evaluations use only two exponentials. -/
def tables (k : ℕ) (f : Coeffs) : Bool :=
  let R := t.b*1.018
  expOK t.c t.x t.X && expOK t.d t.y t.Y &&
  t.ac.ok k f t.a t.x t.X && t.bc.ok k f t.b t.x t.X && t.ad.ok k f t.a t.y t.Y &&
  t.out.ok k f R t.y t.Y && t.big.ok k f (R*1.01) t.y t.Y &&
  t.sqr.ok k f (t.a*1.018*0.0001) t.x t.X &&
  t.u.ok k f (t.a*0.0001) (t.x/10000) (t.X/10000+1) &&
  t.v.ok k f (t.a*0.0001) (t.x/100) (t.X/100+1) &&
  t.small.ok k f (R*0.0001) t.y t.Y && t.off.ok k f R (t.y/10000) (t.Y/10000+1) &&
  t.far.ok k f (R*1.01) (t.y/10000) (t.Y/10000+1) &&
  t.near.ok k f (R*0.0001) (t.y/10000) (t.Y/10000+1)

/-- Directed rounding of the inequalities in PointTests. -/
def passes : Bool :=
  let base := 10000*grid t.u.l.v0 - 0.0001*grid t.ac.u.v0
  let pair := 1000000*grid t.v.l.v0 - 990000*grid t.u.u.v0 - 0.01*grid t.ac.u.v0
  let cost₀ := 100*(grid t.far.u.v0 - grid t.off.l.v0) - 10000*grid t.near.l.v0 +
    0.0001*grid t.out.u.v0
  let cost₁ := 100*(grid t.big.u.v0 - grid t.out.l.v0) - 10000*grid t.small.l.v0 +
    0.0001*grid t.out.u.v0
  decide (0 < t.a ∧ t.a < t.b ∧ t.b ≤ 0.243 ∧ 0.59 ≤ t.c ∧ t.c < t.d ∧ t.d ≤ 0.622 ∧
    grid t.ac.u.v0 < t.c ∧ 0 < grid t.bc.l.v0 - t.c + (t.d-t.c)*(grid t.bc.l.v1-1) ∧
    grid t.bc.u.v1 < 1 ∧ 1 < grid t.ad.l.v1 ∧ grid t.out.u.v0 ≤ t.c+0.77*0.018 ∧
    grid t.out.u.v1 ≤ 1+1.11*0.018 ∧ 2.43 ≤ grid t.ac.l.v2 ∧ grid t.out.u.v2 ≤ 3 ∧
    grid t.out.u.v3 ≤ 3.53*grid t.ac.l.v2 ∧ grid t.out.u.v4 ≤ 16*grid t.ac.l.v2 ∧
    100*(100*grid t.big.u.v0/101 - grid t.out.l.v0) ≤ 0.16 ∧
    100*(100*grid t.big.u.v1/101 - grid t.out.l.v1) ≤ 0.14 ∧
    0.9571*grid t.out.u.v2 ≤ 10000*grid t.sqr.l.v2 ∧ 0.205 ≤ pair ∧
    0 < 3*(base-cost₀)+(pair-cost₁) ∧ cost₁ < pair)

private lemma small_div (x : ℝ) : x / 0.0001 = 10000*x := by
  rw [show (0.0001:ℝ) = 1/10000 by norm_num]; ring

private lemma big_div (x : ℝ) : x / 1.01 = 100*x/101 := by
  rw [show (1.01:ℝ) = 101/100 by norm_num]; ring

theorem sound {m k : ℕ} {f : Coeffs} (pr : PrefixOK m k f)
    (h : t.tables k f = true) (check : t.passes = true) : PointTests m t.a t.b t.c t.d := by
  simp only [tables,Bool.and_eq_true,and_assoc] at h
  obtain ⟨ec,ed,ac,bc,ad,out,big,sqr,u,v,small,off,far,near⟩ := h
  have c := exp_range ec
  have d := exp_range ed
  have shift {z : ℝ} {x X : ℕ} (e : Range (exp z) x X ∧ exp z ≤ 2) :=
    shifted_exp (k := 10000) (v := eps) e.1 (by norm_num [eps]) (by norm_num [eps]) e.2
      rfl (by norm_num [eps]) (by decide)
  have short := shifted_exp (k := 100) (v := 0.01) c.1 (by norm_num) (by norm_num) c.2
    rfl (by norm_num) (by decide)
  replace ac := sample pr c ac
  replace bc := sample pr c bc
  replace ad := sample pr d ad
  replace out := sample pr d out
  replace big := sample pr d big
  replace sqr := sample pr c sqr
  replace u := sample pr (shift c) u
  replace v := sample pr short v
  replace small := sample pr d small
  replace off := sample pr (shift d) off
  replace far := sample pr (shift d) far
  replace near := sample pr (shift d) near
  simp only [passes,decide_eq_true_eq,← Rat.cast_le (K := ℝ),← Rat.cast_lt (K := ℝ)] at check
  push_cast at check out big sqr u v small off far near
  obtain ⟨p,q,r,l,j,z,left,tan,low,high,mass,slope,lo,hi,third,fourth,rad,mix,sq,pair,f₀,f₁⟩ := check
  refine ⟨p,q,r,l,j,z,(grid_range.mp ac.m0).2.trans_lt left,?_,
    (grid_range.mp bc.m1).2.trans_lt low,high.trans_le (grid_range.mp ad.m1).1,
    (grid_range.mp out.m0).2.trans mass,(grid_range.mp out.m1).2.trans slope,
    lo.trans (grid_range.mp ac.m2).1,(grid_range.mp out.m2).2.trans hi,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact tan.trans_le (add_le_add (sub_le_sub (grid_range.mp bc.m0).1 le_rfl)
      (mul_le_mul_of_nonneg_left (sub_le_sub (grid_range.mp bc.m1).1 le_rfl)
        (sub_nonneg.mpr j.le)))
  · linarith only [third,(grid_range.mp out.m3).2,(grid_range.mp ac.m2).1]
  · linarith only [fourth,(grid_range.mp out.m4).2,(grid_range.mp ac.m2).1]
  all_goals
    simp only [sec,probe,margin,base0,base2,cost,Real.log_one,add_zero,mul_one,div_one,
      eps,grow,small_div,big_div]
  · linarith only [rad,(grid_range.mp big.m0).2,(grid_range.mp out.m0).1]
  · linarith only [mix,(grid_range.mp big.m1).2,(grid_range.mp out.m1).1]
  · linarith only [sq,(grid_range.mp sqr.m2).1,(grid_range.mp out.m2).2]
  · linarith only [pair,(grid_range.mp v.m0).1,(grid_range.mp u.m0).2,(grid_range.mp ac.m0).2]
  all_goals
    linarith only [f₀,f₁,(grid_range.mp u.m0).1,(grid_range.mp u.m0).2,(grid_range.mp v.m0).1,
      (grid_range.mp ac.m0).2,(grid_range.mp far.m0).2,(grid_range.mp off.m0).1,
      (grid_range.mp near.m0).1,(grid_range.mp out.m0).2,(grid_range.mp big.m0).2,
      (grid_range.mp out.m0).1,(grid_range.mp small.m0).1]

end Box
end KimPark.Sharp.Cert
