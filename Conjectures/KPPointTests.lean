import Conjectures.KPProbeFront

/-! The remaining data are inequalities between scalar evaluations
of the block recurrence. No coefficient arrays occur in the input. -/
noncomputable section
namespace KimPark.Sharp.Cert
open Real Finset Set
set_option maxHeartbeats 2300000


structure PointTests (m : ℕ) (a b c d : ℝ) : Prop where
  positive : 0 < a
  order : a < b
  small : b ≤ 0.243
  low : 0.59 ≤ c
  heights : c < d
  high : d ≤ 0.622
  left : val m a c 0 < c
  tangent : 0 < val m b c 0 - c + (d-c)*(val m b c 1 - 1)
  lower_side : val m b c 1 < 1
  upper_side : 1 < val m a d 1
  mass : val m (b*1.018) d 0 ≤ c+0.77*0.018
  slope : val m (b*1.018) d 1 ≤ 1+1.11*0.018
  lower : 2.43 ≤ val m a c 2
  upper : val m (b*1.018) d 2 ≤ 3
  third : val m (b*1.018) d 3 ≤ 3.53*val m a c 2
  fourth : val m (b*1.018) d 4 ≤ 16*val m a c 2
  radial : sec m (b*1.018) d 0 ≤ 0.16
  mixed : sec m (b*1.018) d 1 ≤ 0.14
  square : 0.957*val m (b*1.018) d 2 ≤
    probe m (a*1.018) c eps 1 2 - eps*val m (b*1.018) d 2
  pair : 0.205 ≤ base2 m a c
  frontLo : 0 < margin m a c (b*1.018) d 0.25
  frontHi : 0 < margin m a c (b*1.018) d 1

theorem PointTests.tests {m : ℕ} {a b c d : ℝ} (h : PointTests m a b c d) :
    FiniteTests m a b c d := by
  have p := h.positive.trans h.order
  have s := h.order.le.trans h.small
  have q : b*1.018*grow ≤ 0.25 := by unfold grow; linarith [h.small]
  refine ⟨h.positive,h.order,h.small,h.low,h.heights,h.high,?_,?_,?_,?_,?_,?_⟩
  · have u := exp_le_exp.mpr (show d ≤ 0.65 by linarith [h.high])
    rw [show -0.65-d = -(0.65+d) by ring,exp_neg,exp_add]
    apply (le_inv_comm₀ (by norm_num) (by positivity)).mpr
    exact (mul_le_mul exp_small (u.trans exp_small) (exp_pos _).le (by norm_num)).trans
      (by norm_num)
  · rw [(values ..).1]; linarith [h.left]
  · rw [(values ..).1,(values ..).2,min_eq_right (sub_nonpos.mpr h.lower_side.le)]
    exact h.tangent
  · rw [(values ..).2]; linarith [h.lower_side]
  · rw [(values ..).2]; linarith [h.upper_side]
  intro B L T g z k
  have x := inner h.positive s g z
  have y := outer_row h.positive s g
  have t := outer_row p h.small k
  obtain ⟨u0,u1,u2,u3,u4⟩ := t.exact
  have e := x.exact.2.2.1
  refine ⟨u0.trans_le h.mass,u1.trans_le h.slope,h.lower.trans_eq e.symm,
    u2.trans_le h.upper,by rw [u3,e]; exact h.third,by rw [u4,e]; exact h.fourth,
    ?_,?_,?_,?_,probe_front x t q (by norm_num) (by norm_num) h.frontLo,
    probe_front x t q zero_le_one le_rfl h.frontHi⟩
  · obtain ⟨v,f,r⟩ := t.rad q (k := 0) (by decide)
    exact ⟨v,by simpa using f,r.trans h.radial⟩
  · obtain ⟨v,f,r⟩ := t.rad q (k := 1) (by decide)
    exact ⟨v,by simpa using f,r.trans h.mixed⟩
  · obtain ⟨v,f,r⟩ := y.leading
    have le := (moments_mono (g.mono k h.positive h.order.le h.heights.le)).2.2.1
    rw [y.exact.2.2.1,u2] at le
    refine ⟨v,f,?_⟩
    rw [u2]
    exact h.square.trans ((sub_le_sub_left (mul_le_mul_of_nonneg_left le
      (by norm_num [eps] : 0 ≤ eps)) _).trans r)
  · obtain ⟨v,f,r⟩ := x.first.2
    exact ⟨v,f,h.pair.trans r⟩

end KimPark.Sharp.Cert
