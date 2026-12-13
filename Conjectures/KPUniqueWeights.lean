import Conjectures.KPExpansion

/-! Recover the coefficients from a single ray. Bounded marking degree
lets us encode the two indices injectively by (m+1)(n+1)+j. -/
noncomputable section
namespace KimPark.Sharp
open Real Set Filter Topology
set_option maxHeartbeats 1500000

private def degree (m : ℕ) (i : Idx) := (m+1)*(i.1+1)+i.2

private lemma degree_inj {m : ℕ} {i j : Idx} (a : i.2 ≤ m) (b : j.2 ≤ m)
    (e : degree m i = degree m j) : i = j := by
  have t := congrArg (· % (m+1)) e
  have u := congrArg (· / (m+1)) e
  simp only [degree,Nat.mul_add_mod,Nat.mod_eq_of_lt (Nat.lt_succ_of_le a),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le b)] at t
  simp only [degree,Nat.mul_add_div (Nat.succ_pos m),Nat.div_eq_of_lt (Nat.lt_succ_of_le a),
    Nat.div_eq_of_lt (Nat.lt_succ_of_le b),Nat.add_zero,Nat.succ.injEq] at u
  exact Prod.ext u t

private lemma ray {m : ℕ} {r η : ℝ} {t : Weights} (g : Generates m r width η t)
    {z : ℝ} (p : 0 < z) (q : z < 1) :
    HasSum (fun i => (↑(t.p i * z^(degree m i)) : ℂ))
      (Phi m r ↑(width+((m:ℝ)+1)*log z) ↑(η+log z)) := by
  have l := log_neg p q
  apply (g (((m:ℝ)+1)*log z) (log z) (mul_neg_of_pos_of_neg (by positivity) l) l).congr_fun
  intro i
  have e : z^degree m i = exp ((degree m i:ℝ)*log z) := by rw [exp_nat_mul,exp_log p]
  rw [e,mul_assoc,← exp_add]
  have h : (degree m i:ℝ)*log z =
      ((i.1:ℝ)+1)*(((m:ℝ)+1)*log z) + i.2*log z := by
    unfold degree
    push_cast
    ring
  rw [h]

private lemma first_zero {v : Idx → ℝ} {m : ℕ} (s : Summable v)
    (cap : ∀ i, m < i.2 → v i = 0)
    (zero : ∀ z ∈ Ioo (0:ℝ) 1, HasSum (fun j => v j * z^(degree m j)) 0)
    (i : Idx) : v i = 0 := by
  suffices h : ∀ n : ℕ, ∀ j, degree m j = n → v j = 0 from h _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j hj
    by_cases q : m < j.2
    · exact cap j q
    let f (z : ℝ) (k : Idx) := v k*z^(degree m k-n)
    have c : ContinuousOn (fun z => ∑' k, f z k) (Icc (0:ℝ) 1) := by
      refine continuousOn_tsum (f := fun k z => f z k) (by intro k; unfold f; fun_prop) s.abs ?_
      intro k z hz
      unfold f
      rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hz.1]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hz.1 hz.2)
    have val (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) : ∑' k, f z k = 0 := by
      apply HasSum.tsum_eq
      apply (hasSum_mul_right_iff (pow_ne_zero n hz.1.ne')).mp
      rw [zero_mul]
      apply (zero z hz).congr_fun
      intro k
      rcases lt_or_ge (degree m k) n with lt|le
      · simp [f,ih _ lt k rfl]
      · unfold f
        rw [mul_assoc,← pow_add,Nat.sub_add_cancel le]
    have z : (∑' k, f 0 k) = 0 := by
      have l := (c 0 (left_mem_Icc.mpr zero_le_one)).mono (Ioo_subset_Icc_self)
      haveI : NeBot (𝓝[Ioo (0:ℝ) 1] 0) := by
        rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
        infer_instance
      exact tendsto_nhds_unique l (tendsto_const_nhds.congr'
        (eventually_mem_nhdsWithin.mono fun a ha => (val a ha).symm))
    rw [tsum_eq_single j] at z
    · simpa [f,hj] using z
    · intro k ne
      rcases lt_trichotomy (degree m k) n with lt|eq|gt
      · simp [f,ih _ lt k rfl]
      · by_cases a : m < k.2
        · simp [f,cap k a]
        · exact False.elim (ne (degree_inj (le_of_not_gt a) (le_of_not_gt q) (eq.trans hj.symm)))
      · simp [f,zero_pow (Nat.sub_pos_of_lt gt).ne']

theorem unique_weights {m : ℕ} {r η : ℝ} {t u : Weights}
    (gt : Generates m r width η t) (gu : Generates m r width η u)
    (ct : ∀ i : Idx, m < i.2 → t.p i = 0) (cu : ∀ i : Idx, m < i.2 → u.p i = 0) :
    t.p = u.p := by
  funext i
  apply sub_eq_zero.mp
  refine first_zero (v := fun j => t.p j - u.p j) (m := m)
    (t.mass.summable.sub u.mass.summable) (fun j h => by simp only [ct j h,cu j h,sub_zero]) ?_ i
  intro z hz
  have a := (ray gt hz.1 hz.2).sub (ray gu hz.1 hz.2)
  rw [sub_self] at a
  apply Complex.hasSum_ofReal.mp
  simpa only [sub_mul,Complex.ofReal_sub,Complex.ofReal_zero] using a

end KimPark.Sharp
