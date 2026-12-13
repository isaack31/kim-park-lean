import Conjectures.KPFinite
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-! Digit extraction for the finite Kim–Park certificates. -/
namespace KPFinite

def msetTerm (w v : ℕ → ℕ) (n : ℕ) :=
  evalSum (fun i => evalSum (fun k => i * w i * v (n-i*k)) (n/i)) n

def groupTerm (F : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (j n : ℕ) :=
  evalSum (fun k => F 0 * B (j-k) n +
    evalSum (fun i => F i * B (j-k) (n-i*k)) (n/k)) j

variable {cfg : Window}

theorem small_zero {u : ℕ} (h : cfg.small u = true) : cfg.coeff u 0 = 1 := by
  simp only [Window.small, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

namespace Decode

def X (cfg : Window) : ℕ := 2 ^ cfg.bits
def L (cfg : Window) : ℕ := 2 ^ cfg.limit

lemma pos : 0 < X cfg := by cases cfg <;> decide +kernel

lemma coeff_eq (u i : ℕ) : cfg.coeff u i = u / X cfg ^ i % X cfg := by
  simp [Window.coeff, X, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, pow_mul]

lemma cut_eq (u : ℕ) : cfg.cut u = u % X cfg ^ (cfg.N+1) := by
  simp [Window.cut, X, Nat.shiftLeft_eq, pow_mul]

lemma left (u i : ℕ) : (u <<< (cfg.bits*i)) = u * X cfg ^ i := by
  simp [X, Nat.shiftLeft_eq, pow_mul]

def pack (cfg : Window) (a : ℕ → ℕ) : ℕ → ℕ
 | 0 => 0
 | k+1 => pack cfg a k + X cfg ^ k * a k

lemma pack_coeff (u k : ℕ) : pack cfg (cfg.coeff u) k = u % X cfg ^ k := by
  induction k with
  | zero => simp [pack, Nat.mod_one]
  | succ k ih => rw [pack, ih, coeff_eq, pow_succ, Nat.mod_mul]

def Rep (cfg : Window) (u : ℕ) (a : ℕ → ℕ) := ∀ k ≤ cfg.N+1, u ≡ pack cfg a k [MOD X cfg ^ k]

lemma rep (u : ℕ) : Rep cfg u (cfg.coeff u) := by
  intro k _
  rw [pack_coeff]
  exact (Nat.mod_modEq _ _).symm

lemma Rep.digit {u a} (h : Rep cfg u a) (bd : ∀ i ≤ cfg.N, a i < X cfg) {n : ℕ} (hn : n ≤ cfg.N) :
    cfg.coeff u n = a n := by
  have pk : ∀ k ≤ cfg.N+1, pack cfg a k < X cfg ^ k := by
    intro k hk
    induction k with
    | zero => simp [pack]
    | succ k ih =>
      rw [pack, pow_succ]
      calc
        _ < X cfg ^ k + X cfg ^ k * a k := Nat.add_lt_add_right (ih (by omega)) _
        _ = X cfg ^ k * (a k + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (bd k (by omega))
  have eq := h (n+1) (by omega)
  rw [Nat.ModEq, Nat.mod_eq_of_lt (pk (n+1) (by omega))] at eq
  rw [coeff_eq, ← Nat.mod_mul_right_div_self, ← pow_succ, eq, pack,
    Nat.add_mul_div_left _ _ (pow_pos pos _), Nat.div_eq_of_lt (pk n (by omega)), zero_add]

lemma zero : Rep cfg 0 (fun _ => 0) := by
  intro k _
  have : pack cfg (fun _ => 0) k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [pack, ih (by omega)]
  rw [this]

lemma Rep.cut' {u a} (h : Rep cfg u a) : Rep cfg (cfg.cut u) a := by
  intro k hk
  rw [cut_eq]
  exact ((Nat.mod_modEq u (X cfg ^ (cfg.N+1))).of_dvd (pow_dvd_pow (X cfg) hk)).trans (h k hk)

lemma Rep.add {u v a b} (h : Rep cfg u a) (g : Rep cfg v b) :
    Rep cfg (u+v) (fun n => a n + b n) := by
  intro k hk
  have eq : pack cfg (fun n => a n + b n) k = pack cfg a k + pack cfg b k := by
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => rw [pack, ih, pack, pack]; ring
  rw [eq]
  exact (h k hk).add (g k hk)

lemma Rep.scale {u a} (h : Rep cfg u a) (c : ℕ) :
    Rep cfg (c*u) (fun n => c * a n) := by
  intro k hk
  have eq : pack cfg (fun n => c * a n) k = c * pack cfg a k := by
    clear hk
    induction k with
    | zero => simp [pack]
    | succ k ih => rw [pack, ih, pack]; ring
  rw [eq]
  exact (h k hk).mul_left c

def shift (a : ℕ → ℕ) (d n : ℕ) := if d ≤ n then a (n-d) else 0

lemma pack_short (a : ℕ → ℕ) {d k : ℕ} (h : k ≤ d) : pack cfg (shift a d) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pack, ih (by omega), shift, show ¬ d ≤ k by omega]

lemma pack_shift (a : ℕ → ℕ) (d k : ℕ) :
    pack cfg (shift a d) (d+k) = X cfg ^ d * pack cfg a k := by
  induction k with
  | zero => simp [pack_short, pack]
  | succ k ih =>
    rw [← Nat.add_assoc, pack, ih, pack, pow_add]
    simp only [shift, Nat.le_add_right, if_true, Nat.add_sub_cancel_left]
    ring

lemma Rep.shift' {u a} (h : Rep cfg u a) (d : ℕ) :
    Rep cfg (u * X cfg ^ d) (shift a d) := by
  intro k hk
  by_cases kd : k ≤ d
  · rw [pack_short a kd]
    exact Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow (X cfg) kd).trans (dvd_mul_left _ _))
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ k by omega)
  rw [pack_shift, pow_add, mul_comm u]
  exact (h l (by omega)).mul_left' _

lemma Rep.coef_shift {u d n : ℕ} (hn : n ≤ cfg.N) (hd : d ≤ n) :
    cfg.coeff (u * X cfg ^ d) n = cfg.coeff u (n-d) := by
  rw [((rep (cfg := cfg) u).shift' d).digit _ hn]
  · simp [shift, hd]
  intro i _
  unfold shift
  split
  · rw [coeff_eq]
    exact Nat.mod_lt _ pos
  · exact pos

lemma sum_rep {u : ℕ → ℕ} {a : ℕ → ℕ → ℕ} {m : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ m → Rep cfg (u i) (a i)) :
    Rep cfg (evalSum u m) (fun n => evalSum (fun i => a i n) m) := by
  induction m with
  | zero => exact zero
  | succ m ih => exact (ih (fun i hi hi' => h i hi (by omega))).add (h (m+1) (by omega) le_rfl)


lemma Rep.ext {u : ℕ} {a b : ℕ → ℕ} (h : Rep cfg u a) (eq : ∀ i ≤ cfg.N, a i = b i) :
    Rep cfg u b := by
  intro k hk
  have e : pack cfg a k = pack cfg b k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pack, pack, ih (by omega), eq k (by omega)]
  rw [← e]
  exact h k hk

lemma sum_eq {f g : ℕ → ℕ} {m : ℕ} (eq : ∀ i, 1 ≤ i → i ≤ m → f i = g i) :
    evalSum f m = evalSum g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [evalSum, evalSum, ih (fun i hi hi' => eq i hi (by omega)), eq (m+1) (by omega) le_rfl]

lemma sum_limit {f g : ℕ → ℕ} {m n : ℕ} (le : n ≤ m)
    (eq : ∀ i, 1 ≤ i → i ≤ m → f i = if i ≤ n then g i else 0) :
    evalSum f m = evalSum g n := by
  induction m, le using Nat.le_induction with
  | base => exact sum_eq fun i hi hi' => (eq i hi hi').trans (if_pos hi')
  | succ m hm ih =>
    rw [evalSum, eq (m+1) (by omega) le_rfl, if_neg (by omega), add_zero]
    exact ih fun i hi hi' => eq i hi (by omega)

lemma sum_bound {f : ℕ → ℕ} {m M c : ℕ} (hm : m ≤ M)
    (bd : ∀ i, 1 ≤ i → i ≤ m → f i ≤ c) :
    evalSum f m ≤ M*c := by
  apply le_trans _ (Nat.mul_le_mul_right c hm)
  clear hm
  induction m with
  | zero => simp [evalSum]
  | succ m ih =>
    rw [evalSum, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi hi' => bd i hi (by omega))) (bd _ (by omega) le_rfl)

lemma small_bound {u : ℕ} (h : cfg.small u = true) : ∀ i ≤ cfg.N, cfg.coeff u i ≤ L cfg := by
  intro i hi
  by_cases ii : i = 0
  · rw [ii, small_zero h]; cases cfg <;> decide +kernel
  simp only [Window.small, Bool.and_eq_true] at h
  have hh := of_decide_eq_true (checks_spec h.2 i (by omega) hi)
  simpa only [Nat.shiftLeft_eq, one_mul, L] using hh.le

lemma scale_digit {u : ℕ} (h : cfg.small u = true) {c : ℕ} (hc : c ≤ cfg.N)
    {n : ℕ} (hn : n ≤ cfg.N) : cfg.coeff (c * u) n = c * cfg.coeff u n := by
  apply ((rep (cfg := cfg) u).scale c).digit _ hn
  intro i hi
  exact lt_of_le_of_lt (Nat.mul_le_mul hc (small_bound h i hi))
    (show cfg.N * L cfg < X cfg by cases cfg <;> decide +kernel)

def single (c n : ℕ) := if n = 0 then c else 0

lemma rep_single (c : ℕ) : Rep cfg c (single c) := by
  intro k hk
  cases k with
  | zero => simp [Nat.ModEq, pack, Nat.mod_one]
  | succ k =>
    have e : pack cfg (single c) (k+1) = c := by
      clear hk
      induction k with
      | zero => simp [pack, single]
      | succ k ih => rw [pack,ih]; simp [single]
    rw [e]

lemma deriv_digit {f : ℕ} (h : cfg.small f = true) {n : ℕ} (hn : n ≤ cfg.N) :
    cfg.coeff (cfg.deriv f) n = n * cfg.coeff f n := by
  have rr : Rep cfg (cfg.deriv f) (fun n => n * cfg.coeff f n) := by
    have rr' : Rep cfg (cfg.deriv f) (fun n => evalSum (fun i => shift (single (i*cfg.coeff f i)) i n) cfg.N) := by
      unfold Window.deriv
      apply sum_rep (a := fun i n => shift (single (i*cfg.coeff f i)) i n)
      intro i _ _
      rw [left]
      exact (rep_single _).shift' _
    apply rr'.ext
    intro k hk
    have er : evalSum (fun i => shift (single (i*cfg.coeff f i)) i k) cfg.N =
        evalSum (fun i => if i = k then i*cfg.coeff f i else 0) k := by
      apply sum_limit hk
      intro i hi hi'
      unfold shift single
      split
      · rw [if_congr (show k-i = 0 ↔ i = k by omega) rfl rfl]
      · rfl
    rw [er]
    cases k with
    | zero => simp [evalSum]
    | succ k =>
      rw [evalSum, if_pos rfl]
      have ez : evalSum (fun i => if i = k+1 then i*cfg.coeff f i else 0) k = evalSum (fun _ => 0) 0 :=
        sum_limit (Nat.zero_le k) (fun i _ hi => by simp [show i ≠ k+1 by omega])
      rw [ez, evalSum, zero_add]
  apply rr.digit _ hn
  intro i hi
  exact lt_of_le_of_lt (Nat.mul_le_mul hi (small_bound h i hi))
    (show cfg.N * L cfg < X cfg by cases cfg <;> decide +kernel)

lemma sum_mul (f : ℕ → ℕ) (u m : ℕ) :
    u * evalSum f m = evalSum (fun i => u * f i) m := by
  induction m with
  | zero => simp [evalSum]
  | succ m ih => rw [evalSum, evalSum, mul_add, ih]

lemma repeated_eq (a i m : ℕ) :
    repeated a (cfg.bits*i) m = evalSum (fun k => a * X cfg ^ (i*k)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [repeated, ih, left, evalSum]
    have aux (n : ℕ) : (evalSum (fun k => a * X cfg ^ (i*k)) n + a) * X cfg ^ i =
        evalSum (fun k => a * X cfg ^ (i*k)) n + a * X cfg ^ (i*(n+1)) := by
      induction n with
      | zero => simp [evalSum]
      | succ n ih' =>
        rw [evalSum, add_right_comm, add_mul, ih', Nat.mul_succ i (n+1), pow_add, mul_assoc]
    exact aux m

lemma rep_multiple (v c : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    Rep cfg (v * repeated c (cfg.bits*i) (cfg.N/i))
        (fun n => evalSum (fun k => c * cfg.coeff v (n-i*k)) (n/i)) := by
  rw [repeated_eq, sum_mul]
  have rr : Rep cfg (evalSum (fun k => v * (c * X cfg ^ (i*k))) (cfg.N/i))
      (fun n => evalSum (fun k => shift (fun t => c * cfg.coeff v t) (i*k) n) (cfg.N/i)) := by
    apply sum_rep (a := fun k => shift (fun t => c * cfg.coeff v t) (i*k))
    intro k _ _
    rw [← mul_assoc, mul_comm v]
    exact ((rep v).scale c).shift' _
  apply rr.ext
  intro n hn
  apply sum_limit (Nat.div_le_div_right hn)
  intro k _ _
  simp only [shift, Nat.le_div_iff_mul_le hi, mul_comm k i]

lemma rep_lambert (v u : ℕ) :
    Rep cfg (v * cfg.lambert u) (msetTerm (cfg.coeff u) (cfg.coeff v)) := by
  rw [Window.lambert, sum_mul]
  have rr : Rep cfg (evalSum (fun i => v * repeated (i * cfg.coeff u i) (cfg.bits*i) (cfg.N/i)) cfg.N)
      (fun n => evalSum (fun i =>
        evalSum (fun k => i * cfg.coeff u i * cfg.coeff v (n-i*k)) (n/i)) cfg.N) := by
    apply sum_rep (a := fun i n => evalSum (fun k => i * cfg.coeff u i * cfg.coeff v (n-i*k)) (n/i))
    intro i hi _
    exact rep_multiple _ _ hi
  apply rr.ext
  intro n hn
  apply sum_limit hn
  intro i hi _
  split
  · rfl
  · rw [Nat.div_eq_of_lt (by omega), evalSum]

lemma mset_coeff {u v : ℕ} {w : ℕ → ℕ} (hv : cfg.small v = true)
    (hu : ∀ i, 1 ≤ i → i ≤ cfg.N → cfg.coeff u i = w i) (bd : ∀ i, 1 ≤ i → i ≤ cfg.N → w i ≤ L cfg)
    (eq : cfg.deriv v = cfg.cut (v * cfg.lambert u)) {n : ℕ} (hn : n ≤ cfg.N) :
    n * cfg.coeff v n = msetTerm w (cfg.coeff v) n := by
  have rr : Rep cfg (cfg.cut (v * cfg.lambert u)) (msetTerm w (cfg.coeff v)) := by
    apply (rep_lambert v u).cut'.ext
    intro k hk
    apply sum_eq
    intro i hi hi'
    rw [hu i hi (by omega)]
  rw [← deriv_digit hv hn, eq]
  apply rr.digit _ hn
  intro k hk
  apply lt_of_le_of_lt _ (show cfg.N * (cfg.N * (cfg.N * L cfg * L cfg)) < X cfg by cases cfg <;> decide +kernel)
  apply sum_bound hk
  intro i hi hi'
  apply sum_bound ((Nat.div_le_self k i).trans hk)
  intro j _ _
  exact Nat.mul_le_mul (Nat.mul_le_mul (hi'.trans hk) (bd i hi (hi'.trans hk)))
    (small_bound hv _ ((Nat.sub_le _ _).trans hk))

lemma forest_coeff {f b : ℕ} (hf : cfg.small f = true) (hb : cfg.small b = true)
    (eq : cfg.deriv f = cfg.cut (f * cfg.lambert (b <<< cfg.bits))) {n : ℕ} (hn : n ≤ cfg.N) :
    n * cfg.coeff f n = msetTerm (fun i => cfg.coeff b (i-1)) (cfg.coeff f) n := by
  refine mset_coeff hf ?_ ?_ eq hn
  · intro i hi hi'
    rw [show (b <<< cfg.bits) = b * X cfg ^ 1 by simp [Nat.shiftLeft_eq, X]]
    exact Rep.coef_shift hi' hi
  · intro i _ hi
    exact small_bound hb _ ((Nat.sub_le _ _).trans hi)

lemma rep_expand (u v : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Rep cfg (cfg.expand u k * v) (fun n => cfg.coeff u 0 * cfg.coeff v n +
      evalSum (fun i => cfg.coeff u i * cfg.coeff v (n-i*k)) (n/k)) := by
  rw [Window.expand, add_mul, mul_comm (evalSum _ _) v, sum_mul]
  apply ((rep v).scale (cfg.coeff u 0)).add
  have rr : Rep cfg (evalSum (fun i => v * (cfg.coeff u i <<< (cfg.bits*(i*k)))) (cfg.N/k))
      (fun n => evalSum (fun i => shift (fun t => cfg.coeff u i * cfg.coeff v t) (i*k) n) (cfg.N/k)) := by
    apply sum_rep (a := fun i => shift (fun t => cfg.coeff u i * cfg.coeff v t) (i*k))
    intro i _ _
    rw [left, ← mul_assoc, mul_comm v]
    exact ((rep v).scale _).shift' _
  apply rr.ext
  intro n hn
  apply sum_limit (Nat.div_le_div_right hn)
  intro i _ _
  simp only [shift, Nat.le_div_iff_mul_le hk]

lemma rep_newton (f : ℕ) (b : ℕ → ℕ) (j : ℕ) :
    Rep cfg (cfg.newton f b j) (groupTerm (cfg.coeff f) (fun r => cfg.coeff (b r)) j) := by
  unfold Window.newton groupTerm
  apply Rep.cut'
  apply sum_rep (a := fun k n => cfg.coeff f 0 * cfg.coeff (b (j-k)) n +
    evalSum (fun i => cfg.coeff f i * cfg.coeff (b (j-k)) (n-i*k)) (n/k))
  intro k hk _
  exact rep_expand f _ hk

lemma newton_coeff {f : ℕ} {b : ℕ → ℕ} {j : ℕ} (hf : cfg.small f = true)
    (hb : ∀ i ≤ j, cfg.small (b i) = true) (hj : j ≤ 11)
    (eq : j * b j = cfg.newton f b j) {n : ℕ} (hn : n ≤ cfg.N) :
    j * cfg.coeff (b j) n = groupTerm (cfg.coeff f) (fun r => cfg.coeff (b r)) j n := by
  rw [← scale_digit (hb j le_rfl) (hj.trans (show 11 ≤ cfg.N by cases cfg <;> decide)) hn, eq]
  apply (rep_newton f b j).digit _ hn
  intro s hs
  apply lt_of_le_of_lt _ (show 11 * (L cfg * L cfg + cfg.N * (L cfg * L cfg)) < X cfg by cases cfg <;> decide +kernel)
  apply sum_bound hj
  intro k _ _
  have bound := small_bound (hb (j-k) (Nat.sub_le _ _))
  apply Nat.add_le_add (Nat.mul_le_mul (small_bound hf _ (Nat.zero_le _)) (bound _ hs))
  apply sum_bound ((Nat.div_le_self s k).trans hs)
  intro i _ hi
  exact Nat.mul_le_mul (small_bound hf _ ((hi.trans (Nat.div_le_self _ _)).trans hs))
    (bound _ ((Nat.sub_le _ _).trans hs))

end Decode

open Decode

variable {m f : ℕ} {b : ℕ → ℕ}

theorem Window.FiniteRows.small_group (h : cfg.FiniteRows m f b) {j : ℕ} (hj : j ≤ m) :
    cfg.small (b j) = true := by
  by_cases h0 : j = 0
  · rw [h0, h.2.2.1]
    cases cfg <;> decide +kernel
  · exact (h.2.2.2 j (by omega) hj).1

theorem Window.FiniteRows.forest (h : cfg.FiniteRows m f b) (_hm : 1 ≤ m) {n : ℕ} (hn : n ≤ cfg.N) :
    n * cfg.coeff f n = msetTerm (fun i => cfg.coeff (b m) (i-1)) (cfg.coeff f) n :=
  forest_coeff h.1 (h.small_group le_rfl) h.2.1 hn

theorem Window.FiniteRows.group (h : cfg.FiniteRows m f b) (hm : m ≤ 11) {j n : ℕ}
    (hj : 1 ≤ j) (hjm : j ≤ m) (hn : n ≤ cfg.N) :
    j * cfg.coeff (b j) n = groupTerm (cfg.coeff f) (fun r => cfg.coeff (b r)) j n :=
  newton_coeff h.1 (fun _ hi => h.small_group (hi.trans hjm)) (hjm.trans hm)
    (h.2.2.2 j hj hjm).2 hn

theorem Window.UnrestrictedRows.forest {b : ℕ} (h : cfg.UnrestrictedRows f b) {n : ℕ} (hn : n ≤ cfg.N) :
    n * cfg.coeff f n = msetTerm (fun i => cfg.coeff b (i-1)) (cfg.coeff f) n :=
  forest_coeff h.1 h.2.2.1 h.2.1 hn

theorem Window.UnrestrictedRows.groups {b : ℕ} (h : cfg.UnrestrictedRows f b) {n : ℕ} (hn : n ≤ cfg.N) :
    n * cfg.coeff b n = msetTerm (cfg.coeff f) (cfg.coeff b) n :=
  mset_coeff h.2.2.1 (fun _ _ _ => rfl) (fun i _ hi => small_bound h.1 i hi) h.2.2.2 hn

end KPFinite
