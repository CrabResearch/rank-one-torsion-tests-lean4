import Mathlib

/-! # Rank-one torsion tests, §§1–3

The distinguished coordinate of a tuple is indexed by `none`. With this convention
the other coordinates do not require any predecessor arithmetic.
-/

noncomputable section
open scoped BigOperators ENat
open Finset
namespace Proofs.RankOneTorsion.RT_A1

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

section Formal
variable {R : Type*} [CommRing R]

def formalMul (c : ℕ) (T : R) : R := (1 + T)^c - 1
def formalAdd (X Y : R) : R := X + Y + X * Y

@[simp] theorem formalMul_zero (T : R) : formalMul 0 T = 0 := by simp [formalMul]
@[simp] theorem formalMul_one (T : R) : formalMul 1 T = T := by simp [formalMul]
@[simp] theorem formalMul_at_zero (c : ℕ) : formalMul c (0 : R) = 0 := by simp [formalMul]

theorem formalMul_comp (a b : ℕ) (T : R) :
    formalMul a (formalMul b T) = formalMul (a*b) T := by
  simp only [formalMul, add_sub_cancel]
  rw [mul_comm, pow_mul]

theorem formalMul_add (a b : ℕ) (T : R) :
    formalMul (a+b) T = formalAdd (formalMul a T) (formalMul b T) := by
  unfold formalAdd formalMul
  rw [pow_add]
  ring

variable (p : ℕ) [hp : Fact p.Prime] [CharP R p]

theorem formalMul_prime_pow (l : ℕ) (T : R) :
    formalMul (p^l) T = T^(p^l) := by
  rw [formalMul, add_pow_char_pow, one_pow, add_sub_cancel_left]

theorem formalMul_prime_mul (b : ℕ) (T : R) :
    formalMul (p*b) T = formalMul b (T^p) := by
  rw [mul_comm, ← formalMul_comp, show formalMul p T = T^p by
    simpa using formalMul_prime_pow p 1 T]

end Formal

def S (p D : ℕ) : ℕ := ∑ j ∈ Icc 1 D, p ^ padicValNat p j

private lemma shiftSum (D : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ Icc 1 D, f j = ∑ j ∈ range D, f (j+1) := by
  symm
  apply sum_bij (fun i _ => i+1)
  · simp
  · intro i _ j _ h; omega
  · intro i hi
    simp only [mem_Icc] at hi
    exact ⟨i-1, mem_range.mpr (by omega), by omega⟩
  · intros; rfl

@[simp] theorem S_zero (p : ℕ) : S p 0 = 0 := by simp [S]
theorem S_succ (p D : ℕ) : S p (D+1) = S p D + p ^ padicValNat p (D+1) := by
  rw [S, S, shiftSum, shiftSum, sum_range_succ]

section Arithmetic
variable (p : ℕ) [hp : Fact p.Prime]

theorem S_step (D : ℕ) : S p D + 1 ≤ S p (D+1) := by
  rw [S_succ]
  exact Nat.add_le_add_left (Nat.one_le_pow _ _ hp.out.pos) _

theorem S_strictMono : StrictMono (S p) :=
  strictMono_nat_of_lt_succ (S_step p)

theorem le_S (D : ℕ) : D ≤ S p D := (S_strictMono p).id_le D

private theorem telescope (v L : ℕ) (hv : v ≤ L) :
    p^v = 1 + ∑ i ∈ range L, if i+1 ≤ v then p^(i+1)-p^i else 0 := by
  conv_lhs => rw [telescopeAux v]
  congr 1
  calc
    _ = ∑ i ∈ range v, if i+1 ≤ v then p^(i+1)-p^i else 0 := by
      exact sum_congr rfl (fun i hi => (ite_eq_left (mem_range.mp hi)).symm)
    _ = _ := sum_subset (range_mono hv) (fun i _ hi => ite_eq_right (by simpa using hi))
where
  telescopeAux (n : ℕ) : p^n = 1 + ∑ i ∈ range n, (p^(i+1)-p^i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ← add_assoc, ← ih]
      have := Nat.pow_le_pow_right hp.out.pos (show n ≤ n+1 by omega)
      omega

theorem S_floor_aux (D L : ℕ) (hL : Nat.log p D ≤ L) :
    S p D = D + ∑ i ∈ range L, (p^(i+1)-p^i) * (D / p^(i+1)) := by
  rw [S, shiftSum]
  calc
    _ = ∑ j ∈ range D, (1 + ∑ i ∈ range L,
          if p^(i+1) ∣ j+1 then p^(i+1)-p^i else 0) := by
        apply sum_congr rfl
        intro j hj
        simp only [padicValNat_dvd_iff_le (Nat.succ_ne_zero j)]
        apply telescope p
        apply le_trans _ hL
        apply Nat.le_log_of_pow_le hp.out.one_lt
        exact (Nat.le_of_dvd (Nat.succ_pos _) (pow_padicValNat_dvd)).trans (mem_range.mp hj)
    _ = _ := by
        rw [sum_add_distrib, sum_comm (s := range D) (t := range L)]
        simp only [sum_const, card_range, smul_eq_mul, mul_one]
        congr 1
        apply sum_congr rfl
        intro i _
        rw [← sum_filter, sum_const, Nat.card_multiples, smul_eq_mul, mul_comm]

theorem S_floor (D : ℕ) :
    S p D = D + ∑ l ∈ Icc 1 (Nat.log p D), (p^l - p^(l-1)) * (D / p^l) := by
  rw [shiftSum]
  exact S_floor_aux p D _ le_rfl

theorem S_superadditive (a b : ℕ) : S p a + S p b ≤ S p (a+b) := by
  let L := Nat.log p (a+b)
  rw [S_floor_aux p a L (Nat.log_mono_right (by omega : a ≤ a+b)),
      S_floor_aux p b L (Nat.log_mono_right (by omega : b ≤ a+b)),
      S_floor_aux p (a+b) L le_rfl, add_add_add_comm, ← sum_add_distrib]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (Nat.div_add_div_le_add_div ..)

theorem S_split {n j : ℕ} (hn : n ≤ j) : S p n + S p (j-n) ≤ S p j := by
  simpa [Nat.add_sub_of_le hn] using S_superadditive p n (j-n)

theorem S_log_bound (D : ℕ) : S p D ≤ D * (1 + Nat.log p D) := by
  rw [S_floor_aux p D _ le_rfl, mul_add, mul_one]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i ∈ range (Nat.log p D), D := by
      apply sum_le_sum
      intro i _
      exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.mul_div_le D _)
    _ = _ := by simp [mul_comm]

end Arithmetic

local instance seriesChar {σ k : Type*} [Field k] (p : ℕ) [CharP k p] :
    CharP (MvPowerSeries σ k) p where
  cast_eq_zero_iff n := by
    rw [← CharP.cast_eq_zero_iff k p]
    constructor
    · intro h
      simpa using congrArg (MvPowerSeries.constantCoeff (σ := σ) (R := k)) h
    · intro h
      simpa using congrArg (MvPowerSeries.C (σ := σ) (R := k)) h

section Nodes
variable {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
open PowerSeries

def node (k : Type*) [Field k] (n : ℕ) : PowerSeries k := formalMul n X

@[simp] theorem node_const (n : ℕ) : constantCoeff (node k n) = 0 := by
  simp [node, formalMul]

private theorem coeff_linear (n : ℕ) : coeff 1 (node k n) = (n : k) := by
  induction n with
  | zero => simp [node]
  | succ n ih =>
    change coeff 1 (formalMul (n+1) (X : PowerSeries k)) = _
    rw [formalMul_add, formalMul_one, formalAdd]
    change coeff 1 (node k n + X + node k n * X) = _
    rw [map_add, map_add, ih, coeff_one_X, coeff_succ_mul_X, coeff_zero_eq_constantCoeff]
    simp

theorem order_node {n : ℕ} (hn : n ≠ 0) :
    order (node k n) = ↑(p ^ padicValNat p n : ℕ) := by
  obtain ⟨m, hm⟩ := pow_padicValNat_dvd (p := p) (n := n)
  let : CharP (PowerSeries k) p := seriesChar p
  have hpm : ¬ p ∣ m := by
    intro hd
    apply pow_succ_padicValNat_not_dvd (p := p) hn
    rw [pow_succ]
    exact (Nat.mul_dvd_mul_left _ hd).trans (dvd_of_eq hm.symm)
  have h1 : order (node k m) = 1 := by
    apply le_antisymm
    · have hc : coeff 1 (node k m) ≠ 0 := by
        rwa [coeff_linear, Ne, CharP.cast_eq_zero_iff k p]
      exact order_le 1 hc
    · exact one_le_order_iff_constCoeff_eq_zero.mpr (node_const m)
  have h : node k n = node k m ^ (p ^ padicValNat p n) := by
    unfold node
    rw [← formalMul_prime_pow p, formalMul_comp, ← hm]
  rw [h, order_pow, h1, nsmul_one]

theorem order_node_sub_of_lt {i j : ℕ} (h : j < i) :
    order (node k i - node k j) = ↑(p ^ padicValNat p (i-j) : ℕ) := by
  have he : node k i - node k j = (1 + node k j) * node k (i-j) := by
    have : node k i = formalAdd (node k j) (node k (i-j)) := by
      unfold node
      rw [← formalMul_add, Nat.add_sub_of_le h.le]
    rw [this, formalAdd]
    ring
  have hu : IsUnit (1 + node k j) := isUnit_iff_constantCoeff.mpr (by simp)
  rw [he, order_mul, order_zero_of_isUnit hu, zero_add, order_node p (by omega)]

theorem order_node_sub {i j : ℕ} (h : i ≠ j) :
    order (node k i - node k j) = ↑(p ^ padicValNat p (Nat.dist i j) : ℕ) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [← neg_sub, order_neg, order_node_sub_of_lt p h, Nat.dist_eq_sub_of_le h.le]
  · rw [order_node_sub_of_lt p h, Nat.dist_eq_sub_of_le_right h.le]

end Nodes

open MvPowerSeries

section Series
variable {k σ τ : Type*} [Field k] [Finite σ]

theorem order_substitution {a : σ → MvPowerSeries τ k}
    (ha : ∀ i, constantCoeff (a i) = 0) (F : MvPowerSeries σ k) :
    F.order ≤ (subst a F).order := by
  have h : 1 ≤ ⨅ i, (a i).order := le_iInf fun i =>
    one_le_order_iff_constCoeff_eq_zero.mpr (ha i)
  exact (show F.order ≤ (⨅ i, (a i).order) * F.order by
    simpa using mul_le_mul_left h F.order).trans
      (le_order_subst (hasSubst_of_constantCoeff_zero ha) F)

theorem lowCoeff {F : MvPowerSeries σ k} {d : ℕ} (h : F.order ≤ d) :
    ∃ m, coeff m F ≠ 0 ∧ m.degree ≤ d := by
  have hf : F.order ≠ ⊤ := ne_of_lt (h.trans_lt (by simp))
  obtain ⟨m, hm, he⟩ := exists_coeff_ne_zero_and_order (ENat.natCast_toNat hf)
  exact ⟨m, hm, by exact_mod_cast he.le.trans h⟩

theorem witness_subst {a : σ → MvPowerSeries τ k} (ha : HasSubst a)
    {F : MvPowerSeries σ k} {m : τ →₀ ℕ} (hm : coeff m (subst a F) ≠ 0) :
    ∃ n, coeff n F ≠ 0 ∧ coeff m (n.prod fun i b => a i ^ b) ≠ 0 := by
  by_contra! h
  apply hm
  rw [coeff_subst ha]
  apply finsum_eq_zero_of_forall_eq_zero
  intro n
  by_cases hn : coeff n F = 0
  · simp [hn]
  · simp [h n hn]

private theorem weight_witness {a : σ → MvPowerSeries τ k}
    (u : σ → ℕ) (w : τ → ℕ) (ha : ∀ i, (u i : ℕ∞) ≤ (a i).weightedOrder w)
    {n : σ →₀ ℕ} {m : τ →₀ ℕ} (hm : coeff m (n.prod fun i b => a i ^ b) ≠ 0) :
    n.weight u ≤ m.weight w := by
  suffices (n.weight u : ℕ∞) ≤ (m.weight w : ℕ∞) by exact_mod_cast this
  refine le_trans ?_ (weightedOrder_le w hm)
  refine le_trans ?_ (le_weightedOrder_prod ..)
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  apply sum_le_sum
  intro i _
  refine le_trans ?_ (le_weightedOrder_pow ..)
  simpa [nsmul_eq_mul] using mul_le_mul_right (ha i) (n i : ℕ∞)

private theorem degree_witness {a : σ → MvPowerSeries τ k}
    (ha : ∀ i, constantCoeff (a i) = 0)
    {n : σ →₀ ℕ} {m : τ →₀ ℕ} (hm : coeff m (n.prod fun i b => a i ^ b) ≠ 0) :
    n.degree ≤ m.degree := by
  simp only [Finsupp.degree_eq_weight_one]
  exact weight_witness _ _ (fun i => by
    simpa [order] using (one_le_order_iff_constCoeff_eq_zero.mpr (ha i))) hm

end Series

section Columns
variable {k I J : Type} [Field k] [Fintype I] [Fintype J] [DecidableEq J]

abbrev Grid (I J : Type) := Option J × I

def block (m : Grid I J →₀ ℕ) (j : Option J) : ℕ := ∑ i, m (j,i)
def outside (j : Option J) (v : Grid I J) : ℕ := if v.1 = j then 0 else 1

theorem sum_block (m : Grid I J →₀ ℕ) : ∑ j, block m j = m.degree := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type]
  rfl

theorem degree_block (m : Grid I J →₀ ℕ) (j : Option J) :
    block m j + m.weight (outside j) = m.degree := by
  rw [← sum_block, Finsupp.weight_eq_sum, Fintype.sum_prod_type]
  conv_rhs => rw [← add_sum_erase _ _ (mem_univ j)]
  congr 1
  rw [← add_sum_erase univ (fun x => ∑ i, m (x,i) • outside j (x,i)) (mem_univ j)]
  simp only [outside, ↓reduceIte, smul_zero, sum_const_zero, zero_add]
  apply sum_congr rfl
  intro a ha
  simp [block, (mem_erase.mp ha).1]

/-- The distinguished column is the sum of the new blocks. -/
def frame (v : Grid I J) : MvPowerSeries (Grid I J) k :=
  if v.1 = none then ∑ j, X (j,v.2) else X v

def unframe (v : Grid I J) : MvPowerSeries (Grid I J) k :=
  if v.1 = none then X v - ∑ j : J, X (some j,v.2) else X v

@[simp] theorem frame_const (v : Grid I J) :
    constantCoeff (frame (k := k) v) = 0 := by simp [frame, apply_ite constantCoeff]
@[simp] theorem unframe_const (v : Grid I J) :
    constantCoeff (unframe (k := k) v) = 0 := by simp [unframe, apply_ite constantCoeff]

theorem order_frame (F : MvPowerSeries (Grid I J) k) :
    (subst (frame (k := k)) F).order = F.order := by
  apply le_antisymm _ (order_substitution (frame_const (k := k)) F)
  have h := order_substitution (unframe_const (k := k) (I := I) (J := J)) (subst (frame (k := k)) F)
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (frame_const (k := k) (I := I) (J := J)))
    (hasSubst_of_constantCoeff_zero (unframe_const (k := k) (I := I) (J := J)))] at h
  have hi : (fun v : Grid I J => subst (unframe (k := k)) (frame (k := k) v)) = X := by
    funext ⟨j,i⟩
    rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero (unframe_const (k := k) (I := I) (J := J)))]
    cases j <;> simp only [frame, reduceCtorEq, ↓reduceIte, Fintype.sum_option,
      map_add, map_sum, substAlgHom_X, unframe]
    simp
  rw [hi, subst_self] at h
  exact h

/-- The same argument works for the linear and formal translations.
The parameter is 0 for the linear change and 1 for the group law. -/
def translate (q : k) (c : Option J) (v : Grid I J) : MvPowerSeries (Grid I J) k :=
  if v.1 = c ∧ c ≠ none then
    X v + X (none,v.2) + C q * X v * X (none,v.2)
  else X v

def complement (q : k) (c : Option J) (v : Grid I J) : MvPowerSeries (Grid I J) k :=
  if v.1 = c ∧ c ≠ none then
    (X v - frame (none,v.2)) * (1 + C q * frame (none,v.2))⁻¹
  else frame v

@[simp] theorem translate_const (q : k) (c : Option J) (v : Grid I J) :
    constantCoeff (translate q c v) = 0 := by simp [translate, apply_ite constantCoeff]
@[simp] theorem complement_const (q : k) (c : Option J) (v : Grid I J) :
    constantCoeff (complement q c v) = 0 := by simp [complement, apply_ite constantCoeff]

theorem translate_frame (q : k) (c : Option J) (F : MvPowerSeries (Grid I J) k) :
    subst (complement q c) (subst (translate q c) F) = subst (frame (k := k)) F := by
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (translate_const _ _))
    (hasSubst_of_constantCoeff_zero (complement_const _ _))]
  congr 1
  funext v
  have ha := hasSubst_of_constantCoeff_zero (complement_const (I := I) q c)
  rw [← substAlgHom_apply ha]
  by_cases h : v.1 = c ∧ c ≠ none
  · have hv : v.1 ≠ none := h.1.symm ▸ h.2
    have hi := MvPowerSeries.inv_mul_cancel
      (1 + C q * frame (none,v.2) : MvPowerSeries (Grid I J) k) (by simp)
    rw [translate, ite_eq_left h, map_add, map_add, map_mul, map_mul, substAlgHom_X,
      substAlgHom_X, substAlgHom_apply, subst_C]
    have h0 : complement q c (none,v.2) = frame (k := k) (none,v.2) := by
      simp [complement, Ne.symm h.2]
    rw [h0, complement, ite_eq_left h, show frame (k := k) v = X v by simp [frame,hv]]
    linear_combination (X v - frame (k := k) (none,v.2)) * hi
  · rw [translate, ite_eq_right h, substAlgHom_X, complement, ite_eq_right h]

private lemma weighted_X {σ : Type} (w : σ → ℕ) (v : σ) :
    weightedOrder w (X v : MvPowerSeries σ k) = w v := by
  rw [X_def, weightedOrder_monomial_of_ne_zero _ one_ne_zero, Finsupp.weight_single,
    one_smul]

theorem complement_weight (q : k) (c : Option J) (v : Grid I J) :
    (outside none v : ℕ∞) ≤ (complement q c v).weightedOrder (outside c) := by
  rcases v with ⟨j,i⟩
  by_cases hj : j = none
  · simp [outside, hj]
  by_cases hc : j = c
  · subst j
    have he : (X (c,i) - frame (none,i) : MvPowerSeries (Grid I J) k) =
        -(∑ l ∈ univ.erase c, X (l,i)) := by
      simp only [frame, ↓reduceIte]
      rw [← add_sum_erase _ (fun l => (X (l,i) : MvPowerSeries (Grid I J) k)) (mem_univ c)]
      abel
    simp only [complement, hj, ne_eq, not_false_eq_true, and_self, ↓reduceIte, he]
    refine le_trans ?_ (le_weightedOrder_mul (outside c))
    refine le_trans ?_ (self_le_add_right ..)
    rw [weightedOrder_neg]
    generalize ht : univ.erase c = t
    have h : c ∉ t := ht ▸ notMem_erase _ _
    clear ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t hjt ih =>
      rw [sum_insert hjt]
      refine le_trans (le_min ?_ (ih (fun hm => h (mem_insert_of_mem hm)))) (min_weightedOrder_le_add _)
      rw [weighted_X]
      have : j ≠ c := by rintro rfl; simp at h
      simp [outside,hj,this]
  · simp [complement, hc, frame, hj, weighted_X, outside]

/-- Find a lowest monomial concentrated in the distinguished block, after one
of the permitted changes of coordinates. -/
theorem change_coordinates (q : k) {F : MvPowerSeries (Grid I J) k} {e : ℕ}
    (he : F.order = e) :
    ∃ c : Option J, ∃ n, coeff n (subst (translate q c) F) ≠ 0 ∧
      n.degree = e ∧ e ≤ (Fintype.card J + 1) * block n none := by
  obtain ⟨m,hm,hdeg⟩ := (order_eq_nat.mp ((order_frame F).trans he)).1
  obtain ⟨c,_,hc⟩ := exists_max_image univ (block m) univ_nonempty
  have hb : e ≤ (Fintype.card J + 1) * block m c := by
    rw [← hdeg, ← sum_block]
    simpa using sum_le_sum (s := univ) hc
  rw [← translate_frame q c] at hm
  obtain ⟨n,hn,hsub⟩ := witness_subst
    (hasSubst_of_constantCoeff_zero (complement_const _ _)) hm
  have hdn := degree_witness (complement_const _ _) hsub
  have hlow := (order_substitution (translate_const (I := I) q c) F).trans (order_le hn)
  rw [he] at hlow
  have hd : n.degree = e := le_antisymm (hdn.trans_eq hdeg) (by exact_mod_cast hlow)
  have hw := weight_witness (outside none) (outside c) (complement_weight q c) hsub
  have h₁ := degree_block n none
  have h₂ := degree_block m c
  exact ⟨c,n,hn,hd,hb.trans (Nat.mul_le_mul_left _ (by omega))⟩

theorem linear_change {P : MvPolynomial (Grid I J) k} {e : ℕ}
    (hP : P.IsHomogeneous e) (h : P ≠ 0) :
    ∃ c : Option J, ∃ n, coeff n (subst (translate (0 : k) c)
      (P : MvPowerSeries (Grid I J) k)) ≠ 0 ∧
      n.degree = e ∧ e ≤ (Fintype.card J + 1) * block n none := by
  apply change_coordinates
  rw [order_eq_nat]
  obtain ⟨m,hm⟩ := MvPolynomial.support_nonempty.mpr h
  constructor
  · exact ⟨m, by simpa using (MvPolynomial.mem_support_iff.mp hm), by rw [Finsupp.degree_eq_weight_one]; exact hP (MvPolynomial.mem_support_iff.mp hm)⟩
  · intro n hn
    rw [MvPolynomial.coeff_coe]
    by_contra hne
    rw [Finsupp.degree_eq_weight_one] at hn
    exact hn.ne (hP hne)

end Columns

section Residues
variable {k I J : Type} [Field k] [Fintype I] [Fintype J] {p : ℕ}

def pack (l : I → Fin p) (n : Grid I J →₀ ℕ) : Grid I J →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => match v.1 with
    | none => (l v.2).val + p * n v
    | some _ => n v

def unpack (p : ℕ) (m : Grid I J →₀ ℕ) : Grid I J →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => match v.1 with
    | none => m v / p
    | some _ => m v

def residue (hp : 0 < p) (m : Grid I J →₀ ℕ) (i : I) : Fin p :=
  ⟨m (none,i) % p, Nat.mod_lt _ hp⟩

theorem pack_unpack (hp : 0 < p) (m : Grid I J →₀ ℕ) :
    pack (residue hp m) (unpack p m) = m := by
  ext ⟨j,i⟩
  cases j <;> simp [pack,unpack,residue,Nat.mod_add_div]

theorem pack_inj (hp : 0 < p) (l : I → Fin p) :
    Function.Injective (pack (J := J) l) := by
  intro n m h
  ext ⟨j,i⟩
  have hh := DFunLike.congr_fun h (j,i)
  cases j <;> simp [pack, hp.ne'] at hh <;> exact hh

def groupSeries (l : I → Fin p) (F : MvPowerSeries (Grid I J) k) :
    MvPowerSeries (Grid I J) k := fun n => coeff (pack l n) F

def rows (m : Grid I J →₀ ℕ) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => m (none,i)

def remVec (l : I → Fin p) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (l i).val

theorem packed_rows (l : I → Fin p) (n : Grid I J →₀ ℕ) :
    rows (pack l n) = remVec l + p • rows n := by
  ext i
  simp [rows,pack,remVec]

def cols (b : J → ℕ) (v : Grid I J) : MvPowerSeries I k :=
  formalMul ((v.1.map b).getD 1) (X v.2)

@[simp] theorem cols_const (b : J → ℕ) (v : Grid I J) :
    constantCoeff (cols (k := k) b v) = 0 := by simp [cols,formalMul]

def otherProd (b : J → ℕ) (m : Grid I J →₀ ℕ) : MvPowerSeries I k :=
  ∏ j : J, ∏ i : I, formalMul (b j) (X i) ^ m (some j,i)

theorem split_prod (b : J → ℕ) (m : Grid I J →₀ ℕ) :
    m.prod (fun v e => (cols (k := k) b v)^e) =
      monomial (rows m) 1 * otherProd b m := by
  classical
  rw [Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type, Fintype.prod_option]
  simp only [cols, Option.map_none, Option.getD_none, formalMul_one, Option.map_some,
    Option.getD_some, otherProd]
  congr 1
  simp only [X_pow_eq, prod_monomial, prod_const_one]
  have he : (∑ i, Finsupp.single i (m (none,i))) = rows m := by
    ext i
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, rows]
  rw [he]

variable [hp : Fact p.Prime] [CharP k p]

theorem split_scaled (b : J → ℕ) (m : Grid I J →₀ ℕ) :
    m.prod (fun v e => (cols (k := k) (fun j => p*b j) v)^e) =
      monomial (rows m) 1 * expand p hp.out.ne_zero (otherProd b m) := by
  rw [split_prod]
  simp only [otherProd, formalMul_prime_mul p]
  simp [formalMul, expand_X]

private theorem restrict_finsum {α β : Type} (f : α → β) (hf : Function.Injective f)
    (g : β → k) (r : α → k) (h : ∀ a, g (f a) = r a)
    (hz : ∀ b, b ∉ Set.range f → g b = 0) : ∑ᶠ b, g b = ∑ᶠ a, r a := by
  classical
  rw [← finsum_emb_domain' hf r]
  apply finsum_congr
  intro b
  split
  next hb => exact (congrArg g (Classical.choose_spec hb)).symm.trans (h _)
  next hb => exact hz b hb

theorem group_coeff (l : I → Fin p) (b : J → ℕ)
    (F : MvPowerSeries (Grid I J) k) (d : I →₀ ℕ) :
    coeff (remVec l + p • d) (subst (cols (k := k) (fun j => p*b j)) F) =
      coeff d (subst (cols (k := k) b) (groupSeries l F)) := by
  classical
  rw [coeff_subst (hasSubst_of_constantCoeff_zero (cols_const (k := k) _)),
    coeff_subst (hasSubst_of_constantCoeff_zero (cols_const (k := k) _))]
  apply restrict_finsum (pack l) (pack_inj hp.out.pos l)
  · intro n
    rw [split_scaled, packed_rows, split_prod]
    have he : otherProd (k := k) b (pack l n) = otherProd b n := by
      simp [otherProd,pack]
    rw [he]
    have he' : monomial (remVec l + p • rows n) (1 : k) *
          expand p hp.out.ne_zero (otherProd b n) =
        monomial (remVec l) 1 * expand p hp.out.ne_zero
          (monomial (rows n) 1 * otherProd b n) := by
      rw [map_mul, expand_monomial, ← mul_assoc, monomial_mul_monomial, one_mul]
    rw [he', coeff_add_monomial_mul, one_mul, coeff_expand_smul]
    rfl
  · intro m hm
    rw [split_scaled, coeff_monomial_mul]
    split
    next hle =>
      have hbad : ∃ i, ¬ p ∣ (remVec l + p • d - rows m) i := by
        by_contra! hall
        apply hm
        refine ⟨unpack p m, ?_⟩
        have hres : residue hp.out.pos m = l := by
          funext i
          apply Fin.ext
          have hi := hle i
          obtain ⟨a,ha⟩ := hall i
          simp [rows,remVec] at hi ha
          have he : (l i).val + p*d i = m (none,i) + p*a := by omega
          have ht := congrArg (· % p) he
          simpa [residue, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (l i).isLt] using ht.symm
        rw [← hres, pack_unpack]
      obtain ⟨i,hi⟩ := hbad
      rw [coeff_expand_of_not_dvd _ _ _ hi]
      simp
    next => simp

end Residues


section Digit
variable {k I J : Type} [Field k] [Fintype I] [Fintype J] [DecidableEq J]
variable (p : ℕ) [hp : Fact p.Prime] [CharP k p]

def theta (p s : ℕ) : ℝ := (((s-1 : ℕ) : ℝ)*p + 1) / ((s : ℝ)*p)
def dropBudget (p t d : ℕ) : ℕ := ((t*p+1)*d) / ((t+1)*p)
def bound (p r h : ℕ) : ℕ := r*(p^h-1)

theorem theta_bounds (t : ℕ) : 0 < theta p (t+1) ∧ theta p (t+1) < 1 := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  simp only [theta, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    linarith

theorem dropBudget_le (t d : ℕ) :
    (dropBudget p t d : ℝ) ≤ theta p (t+1) * d := by
  have hp' := hp.out.pos
  simp only [theta, Nat.add_sub_cancel, div_mul_eq_mul_div]
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self ((t*p+1)*d) ((t+1)*p)

theorem depth_exists (t d : ℕ) : ∃ h : ℕ, theta p (t+1)^h * d < 1 := by
  by_cases hd : d = 0
  · exact ⟨0, by simp [hd]⟩
  obtain ⟨h,hh⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/d by positivity)
    (theta_bounds p t).2
  exact ⟨h,(lt_div_iff₀ (by positivity)).mp hh⟩

def depth (t d : ℕ) : ℕ := Nat.find (depth_exists p t d)

theorem depth_spec (t d : ℕ) : theta p (t+1)^(depth p t d) * d < 1 :=
  Nat.find_spec (depth_exists p t d)

def digitValue (c : Option J) (j : J) : ℕ := if some j = c then 1 else 0

def digits : (h : ℕ) → (Fin h → Option J) → J → ℕ
  | 0, _, _ => 0
  | h+1, w, j => digitValue (w 0) j + p * digits h (fun i => w i.succ) j

theorem compose_digit (c : Option J) (b : J → ℕ) (F : MvPowerSeries (Grid I J) k) :
    subst (cols (k := k) (fun j => p*b j)) (subst (translate (1 : k) c) F) =
      subst (cols (k := k) (fun j => digitValue c j + p*b j)) F := by
  have ha := hasSubst_of_constantCoeff_zero
    (cols_const (I := I) (k := k) (fun j => p*b j))
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (translate_const _ _)) ha]
  congr 1
  funext ⟨j,i⟩
  rw [← substAlgHom_apply ha]
  cases j with
  | none => cases c <;> simp [-substAlgHom_apply, -coe_substAlgHom, translate, substAlgHom_X, cols]
  | some j =>
    by_cases h : some j = c
    · subst c
      simp [-substAlgHom_apply, -coe_substAlgHom, translate, substAlgHom_X, cols, digitValue, formalMul_add, formalAdd]
      ring
    · simp [-substAlgHom_apply, -coe_substAlgHom, translate, substAlgHom_X, cols, digitValue,h]

private theorem unpack_degree (m : Grid I J →₀ ℕ) :
    p * (unpack p m).degree + (p-1)*block m none ≤ p*m.degree := by
  have hx : p * block (unpack p m) none ≤ block m none := by
    unfold block
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    exact Nat.mul_div_le (m (none,i)) p
  have hy : ∀ j : J, block (unpack p m) (some j) = block m (some j) := by
    intro j
    simp [block,unpack]
  rw [← sum_block, ← sum_block m, Fintype.sum_option, Fintype.sum_option]
  simp_rw [hy]
  have h1 := hp.out.pos
  rw [Nat.sub_mul,one_mul]
  rw [mul_add,mul_add]
  have := Nat.le_mul_of_pos_left (block m none) h1
  omega

theorem group_drop {F : MvPowerSeries (Grid I J) k} {d : ℕ}
    (hF : F.order ≤ d) :
    ∃ (c : Option J) (l : I → Fin p),
      (groupSeries l (subst (translate (1 : k) c) F)).order ≤
        ↑(dropBudget p (Fintype.card J) d) := by
  have htop : F.order ≠ ⊤ := ne_of_lt (hF.trans_lt (by simp))
  let e := F.order.toNat
  have he : F.order = e := (ENat.natCast_toNat htop).symm
  have hed : e ≤ d := by exact_mod_cast he.symm.le.trans hF
  obtain ⟨c,m,hm,hd,hw⟩ := change_coordinates (1 : k) he
  refine ⟨c, residue hp.out.pos m, (order_le (d := unpack p m) ?_).trans ?_⟩
  · change coeff (pack (residue hp.out.pos m) (unpack p m)) (subst (translate (1 : k) c) F) ≠ 0
    rwa [pack_unpack]
  · have h := unpack_degree p m
    let t := Fintype.card J
    have aux : (unpack p m).degree ≤ dropBudget p t d := by
      have hp' := hp.out.pos
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < (t+1)*p)).mpr
      rw [hd] at h
      change e ≤ (t+1) * block m none at hw
      have h' := Nat.mul_le_mul_left (t+1) h
      have hw' := Nat.mul_le_mul_left (p-1) hw
      have hs : p-1+1 = p := by omega
      calc
        _ ≤ (t*p+1)*e := by
          have haux : (p-1)*e + e = p*e := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, hs]
          nlinarith only [h', hw', haux]
        _ ≤ _ := Nat.mul_le_mul_left _ hed
    exact_mod_cast aux

theorem digit (F : MvPowerSeries (Grid I J) k) (d h : ℕ)
    (hF : F.order ≤ d) (hh : theta p (Fintype.card J + 1)^h * d < 1) :
    ∃ w : Fin h → Option J, (subst (cols (k := k) (digits p h w)) F).order ≤
      ↑(bound p (Fintype.card I) h) := by
  induction h generalizing F d with
  | zero =>
    have hd : d = 0 := by
      simp only [pow_zero,one_mul] at hh
      have : d < 1 := by exact_mod_cast hh
      omega
    subst d
    let w : Fin 0 → Option J := Fin.elim0
    refine ⟨w, ?_⟩
    have hc : constantCoeff F ≠ 0 := by
      intro hz
      have := (one_le_order_iff_constCoeff_eq_zero.mpr hz).trans hF
      simp at this
    have ha := hasSubst_of_constantCoeff_zero
      (cols_const (I := I) (k := k) (digits p 0 w))
    have hc' : constantCoeff (subst (cols (k := k) (digits p 0 w)) F) = constantCoeff F := by
      have ht := constantCoeff_subst_eq_zero ha (cols_const (k := k) _)
        (f := F - C (constantCoeff F)) (by simp)
      rw [subst_sub ha, subst_C, map_sub, constantCoeff_C] at ht
      exact sub_eq_zero.mp ht
    have ha' : coeff 0 (subst (cols (k := k) (digits p 0 w)) F) ≠ 0 := by
      rw [coeff_zero_eq_constantCoeff_apply,hc']; exact hc
    simpa [bound] using order_le ha'
  | succ h ih =>
    obtain ⟨c,l,hl⟩ := group_drop p hF
    have h' : theta p (Fintype.card J+1)^h * dropBudget p (Fintype.card J) d < 1 := by
      rw [pow_succ, mul_assoc] at hh
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (dropBudget_le p _ _)
        (pow_nonneg (theta_bounds p _).1.le h)) hh
    obtain ⟨w,hw⟩ := ih _ _ hl h'
    obtain ⟨n,hn,hd⟩ := lowCoeff hw
    let b := digits p h w
    refine ⟨Fin.cons c w, ?_⟩
    have hw' : digits p (h+1) (Fin.cons c w) = fun j => digitValue c j + p*b j := by
      funext j
      simp [digits,b]
    rw [hw', ← compose_digit]
    rw [← group_coeff] at hn
    refine (order_le hn).trans ?_
    have hr : (remVec l).degree ≤ Fintype.card I * (p-1) := by
      rw [Finsupp.degree_eq_sum]
      simpa using (sum_le_sum (s := univ) (f := fun i => remVec l i)
        (g := fun _ => p-1) (fun i _ => by
          change (l i).val ≤ p-1
          have := (l i).isLt
          omega))
    have hsum : (remVec l + p • n).degree ≤ bound p (Fintype.card I) (h+1) := by
      rw [map_add,map_nsmul,smul_eq_mul]
      apply (Nat.add_le_add hr (Nat.mul_le_mul_left p hd)).trans
      unfold bound
      rw [pow_succ]
      have hp' := hp.out.pos
      have ht := Nat.one_le_pow h p hp'
      rw [← mul_assoc p, mul_comm p (Fintype.card I), mul_assoc (Fintype.card I) p, ← mul_add]
      apply Nat.mul_le_mul_left
      rw [Nat.mul_sub, mul_one, mul_comm p]
      have := Nat.mul_le_mul_right p ht
      omega
    exact_mod_cast hsum

end Digit


section NewtonNodes
variable {k : Type} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

def B {A : Type*} [CommRing A] (j : ℕ) (T U : A) : A :=
  ∏ i ∈ range j, (U - formalMul i T)

def Bval (k : Type) [Field k] (j n : ℕ) : PowerSeries k :=
  B j PowerSeries.X (node k n)

theorem Bval_zero {j n : ℕ} (hn : n < j) : Bval k j n = 0 := by
  apply prod_eq_zero (mem_range.mpr hn)
  exact sub_self _

theorem sharpness {j n : ℕ} (hn : j ≤ n) :
    (Bval k j n).order = ↑(S p n - S p (n-j)) ∧ S p j ≤ S p n - S p (n-j) := by
  refine ⟨?_, Nat.le_sub_of_add_le (S_split p hn)⟩
  induction j with
  | zero => simp [Bval,B]
  | succ j ih =>
    have hj : j < n := hn
    have he : Bval k (j+1) n = Bval k j n * (node k n - node k j) := by
      simp [Bval,B,prod_range_succ,node]
    have he' : S p (n-j) = S p (n-(j+1)) + p^padicValNat p (n-j) := by
      simpa only [show n-(j+1)+1 = n-j by omega] using S_succ p (n-(j+1))
    have hh := (S_strictMono p).monotone (Nat.sub_le n j)
    rw [he, PowerSeries.order_mul, ih hj.le, order_node_sub_of_lt p hj, ← Nat.cast_add]
    congr 1
    omega

theorem sharpness_eq (e : ℕ) : (Bval k e e).order = ↑(S p e) := by
  simpa using (sharpness (k := k) p (le_refl e)).1

def denom (k : Type) [Field k] (j n : ℕ) : PowerSeries k :=
  ∏ i ∈ (range (j+1)).erase n, (node k n - node k i)

theorem denom_order {j n : ℕ} (hn : n ≤ j) :
    (denom k j n).order = ↑(S p n + S p (j-n)) := by
  have hdis : Disjoint (range n) (Icc (n+1) j) := by
    simp [Finset.disjoint_left]; omega
  have he : (range (j+1)).erase n = range n ∪ Icc (n+1) j := by
    ext i
    simp; omega
  rw [denom, he, prod_union hdis, PowerSeries.order_mul]
  change (Bval k n n).order + _ = _
  rw [sharpness_eq p, Nat.cast_add, PowerSeries.order_prod]
  congr 1
  rw [S, Nat.cast_sum]
  apply sum_bij (fun i _ => i-n)
  · intro i hi
    simp only [mem_Icc] at *
    omega
  · intro a ha b hb hab
    simp only [mem_Icc] at *
    omega
  · intro i hi
    simp only [mem_Icc] at hi
    exact ⟨n+i, mem_Icc.mpr (by omega), by omega⟩
  · intro i hi
    rw [← neg_sub, PowerSeries.order_neg, order_node_sub_of_lt p (mem_Icc.mp hi).1]

theorem denom_dvd {j n : ℕ} (hn : n ≤ j) :
    denom k j n ∣ (PowerSeries.X : PowerSeries k) ^ S p j := by
  let f := denom k j n
  have he : f.order = ↑(S p n + S p (j-n)) := denom_order p hn
  have hf : f ≠ 0 := by
    intro hz
    rw [hz, PowerSeries.order_zero] at he
    exact ENat.natCast_ne_top _ he.symm
  have hu := PowerSeries.isUnit_divided_by_X_pow_order hf
  have hd : f ∣ (PowerSeries.X : PowerSeries k) ^ f.order.toNat := by
    conv_lhs => rw [← PowerSeries.X_pow_order_mul_divXPowOrder (f := f)]
    exact (mul_dvd_mul_left _ (hu.dvd : f.divXPowOrder ∣ 1)).trans (dvd_of_eq (mul_one _))
  apply hd.trans
  apply pow_dvd_pow
  rw [he, ENat.toNat_natCast]
  exact S_split p hn

end NewtonNodes


section Newton
variable {k I : Type} [Field k] [Fintype I]

def liftT : PowerSeries k →ₐ[k] MvPowerSeries (Option I) k :=
  substAlgHom (a := fun _ : Unit => X (none : Option I))
    (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _)

@[simp] theorem liftT_X : liftT (I := I) (PowerSeries.X : PowerSeries k) = X none :=
  substAlgHom_X _ ()

@[simp] theorem liftT_node (j : ℕ) :
    liftT (I := I) (node k j) = formalMul j (X none) := by simp [node,formalMul]

def basisTerm (k : Type) [Field k] (a : I → ℕ) : MvPowerSeries (Option I) k :=
  ∏ i, B (a i) (X none) (X (some i))

def newton (s : Finset (I → ℕ)) (g : (I → ℕ) → PowerSeries k) :=
  ∑ a ∈ s, liftT (g a) * basisTerm k a

def HasNewton (F : MvPowerSeries (Option I) k) : Prop :=
  ∃ s g, F = newton s g

def HasNewtonAt (d : ℕ) (F : MvPowerSeries (Option I) k) : Prop :=
  ∃ s g, F = newton s g ∧ ∀ a ∈ s, (d : ℕ∞) ≤ (g a).order + ↑(∑ i, a i)

theorem newton_single {d : ℕ} (a : I → ℕ) (c : PowerSeries k)
    (hc : (d : ℕ∞) ≤ c.order + ↑(∑ i, a i)) :
    HasNewtonAt d (liftT c * basisTerm k a) :=
  ⟨{a},fun _ => c, by simp [newton], by simpa using hc⟩

theorem newton_add {d : ℕ} {F G : MvPowerSeries (Option I) k}
    (hF : HasNewtonAt d F) (hG : HasNewtonAt d G) : HasNewtonAt d (F+G) := by
  classical
  obtain ⟨s,g,rfl,hg⟩ := hF
  obtain ⟨t,h,rfl,hh⟩ := hG
  refine ⟨s ∪ t, fun a => (if a ∈ s then g a else 0) + (if a ∈ t then h a else 0), ?_, ?_⟩
  · have hs : (s ∪ t).filter (· ∈ s) = s := by ext; simp
    have ht : (s ∪ t).filter (· ∈ t) = t := by ext; simp
    simp only [newton, map_add, add_mul, sum_add_distrib, apply_ite liftT, map_zero,
      ite_mul, zero_mul, ← sum_filter, hs, ht]
  · intro a _
    apply le_trans _ (add_le_add_left (PowerSeries.min_order_le_order_add _ _) _)
    rw [← min_add_add_right]
    apply le_min
    · split
      next ha => exact hg a ha
      next => simp
    · split
      next ha => exact hh a ha
      next => simp

theorem newton_sum {d : ℕ} {α : Type} (s : Finset α) (f : α → MvPowerSeries (Option I) k)
    (h : ∀ a ∈ s, HasNewtonAt d (f a)) : HasNewtonAt d (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, fun _ => 0, by simp [newton], by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact newton_add (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem basisTerm_mul (k : Type) [Field k] (a : I → ℕ) (i : I) [DecidableEq I] :
    basisTerm k (a + Pi.single i 1) =
      basisTerm k a * (X (some i) - formalMul (a i) (X none)) := by
  unfold basisTerm
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ (fun j =>
    B (a j) (X none) (X (some j)) : I → MvPowerSeries (Option I) k) (mem_univ i), mul_assoc]
  congr 1
  · apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  · simp [B, prod_range_succ]

theorem newton_mul_X {d : ℕ} {F : MvPowerSeries (Option I) k}
    (h : HasNewtonAt d F) (v : Option I) : HasNewtonAt (d+1) (F * X v) := by
  classical
  obtain ⟨s,g,rfl,hg⟩ := h
  rw [newton, sum_mul]
  apply newton_sum
  intro a ha
  have ht : ↑(d+1) ≤ (g a).order + ↑(∑ i, a i) + (1:ℕ∞) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add (hg a ha) le_rfl
  have hc (u : PowerSeries k) (hu : 1 ≤ u.order) :
      ↑(d+1) ≤ (g a * u).order + ↑(∑ i, a i) := by
    rw [PowerSeries.order_mul,add_right_comm]
    exact ht.trans (add_le_add le_rfl hu)
  cases v with
  | none =>
    convert newton_single a (g a * PowerSeries.X) (hc _ PowerSeries.order_X.ge) using 1
    rw [map_mul, liftT_X]
    ring
  | some i =>
    have hi : ↑(d+1) ≤ (g a).order + ↑(∑ j, (a + Pi.single i 1 : I → ℕ) j) := by
      simpa [sum_add_distrib,add_assoc] using ht
    have hn := PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (node_const (k := k) (a i))
    convert newton_add (newton_single (a + Pi.single i 1) (g a) hi)
      (newton_single a (g a * node k (a i)) (hc _ hn)) using 1
    rw [basisTerm_mul, map_mul, liftT_node]
    ring

theorem newton_monomial (m : Option I →₀ ℕ) (c : k) :
    HasNewtonAt m.degree (monomial m c) := by
  classical
  induction m using Finsupp.induction₂ with
  | zero =>
    rw [map_zero, monomial_zero_eq_C]
    convert newton_single (d := 0) (0 : I → ℕ) (C c : PowerSeries k) (by simp) using 1
    simp [basisTerm, B, liftT, subst_C]
  | add_single i n m _ _ ih =>
    have hp (n : ℕ) : HasNewtonAt (m.degree+n) (monomial m c * X i ^ n) := by
      induction n with
      | zero => simpa using ih
      | succ n ih =>
        rw [pow_succ, ← mul_assoc, ← Nat.add_assoc]
        exact newton_mul_X ih i
    simpa only [map_add, Finsupp.degree_single, X_pow_eq, monomial_mul_monomial, mul_one]
      using hp n

/-- Newton expansion respects the total-degree filtration. -/
theorem newton_filtered (P : MvPolynomial (Option I) k) {d : ℕ}
    (hd : (d : ℕ∞) ≤ (P : MvPowerSeries (Option I) k).order) :
    HasNewtonAt d (P : MvPowerSeries (Option I) k) := by
  classical
  let f : MvPolynomial (Option I) k →+* MvPowerSeries (Option I) k :=
    MvPolynomial.coeToMvPowerSeries.ringHom
  change HasNewtonAt d (f P)
  rw [P.as_sum,map_sum]
  apply newton_sum
  intro m hm
  have hn : coeff m (P : MvPowerSeries (Option I) k) ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  obtain ⟨s,g,he,hg⟩ := newton_monomial m (P.coeff m)
  rw [show f (MvPolynomial.monomial m (P.coeff m)) = monomial m (P.coeff m) from MvPolynomial.coe_monomial ..]
  exact ⟨s,g,he,fun a ha => (hd.trans (order_le hn)).trans (hg a ha)⟩

theorem newton_exists (P : MvPolynomial (Option I) k) :
    HasNewton (P : MvPowerSeries (Option I) k) := by
  obtain ⟨s,g,he,_⟩ := newton_filtered P (d := 0) (by simp)
  exact ⟨s,g,he⟩

def rowNodes (k : Type) [Field k] (n : I → ℕ) (v : Option I) : PowerSeries k :=
  node k ((v.map n).getD 1)

theorem rowNodes_const (n : I → ℕ) (v : Option I) :
    constantCoeff (rowNodes k n v) = 0 := node_const _

def atNodes (n : I → ℕ) : MvPowerSeries (Option I) k →ₐ[k] PowerSeries k :=
  substAlgHom (hasSubst_of_constantCoeff_zero (rowNodes_const (k := k) n))

@[simp] theorem atNodes_X (n : I → ℕ) (v : Option I) :
    atNodes (k := k) n (X v) = rowNodes k n v :=
  substAlgHom_X _ v

@[simp] theorem atNodes_lift (n : I → ℕ) (f : PowerSeries k) : atNodes n (liftT f) = f := by
  unfold atNodes liftT
  rw [substAlgHom_apply, substAlgHom_apply, subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero (a := fun _ : Unit => (X (none : Option I) :
      MvPowerSeries (Option I) k)) (fun _ => constantCoeff_X _))
    (hasSubst_of_constantCoeff_zero (rowNodes_const (k := k) n))]
  have he : (fun _ : Unit => subst (rowNodes k n) (X none : MvPowerSeries (Option I) k)) = X := by
    funext u
    rw [subst_X (hasSubst_of_constantCoeff_zero (rowNodes_const (k := k) n))]
    cases u
    change formalMul 1 (PowerSeries.X : PowerSeries k) = _
    exact formalMul_one _
  rw [he, subst_self]
  rfl

theorem atNodes_basis (n a : I → ℕ) :
    atNodes n (basisTerm k a) = ∏ i, Bval k (a i) (n i) := by
  simp only [basisTerm, Bval, B, map_prod, map_sub, formalMul, map_pow, map_add, map_one,
    atNodes_X, rowNodes, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some]
  simp [node]

theorem order_basis_ge (a : I → ℕ) :
    ↑(∑ i, a i) ≤ (basisTerm k a).order := by
  rw [basisTerm, Nat.cast_sum]
  apply le_trans _ (le_order_prod ..)
  apply sum_le_sum
  intro i _
  rw [B]
  apply le_trans _ (le_order_prod ..)
  calc
    _ = ∑ _j ∈ range (a i), (1 : ℕ∞) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      rw [one_le_order_iff_constCoeff_eq_zero]
      simp [formalMul]

theorem order_sum_ge {σ α : Type} (s : Finset α) (f : α → MvPowerSeries σ k)
    {b : ℕ∞} (hb : ∀ i ∈ s, b ≤ (f i).order) : b ≤ (∑ i ∈ s, f i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact le_trans (le_min (hb i (mem_insert_self ..))
      (ih fun j hj => hb j (mem_insert_of_mem hj))) min_order_le_add

theorem newton_low {s : Finset (I → ℕ)} {g : (I → ℕ) → PowerSeries k}
    {e : ℕ} (he : (newton s g).order ≤ e) :
    ∃ a ∈ s, (g a).order + ↑(∑ i, a i) ≤ e := by
  by_contra! h
  have hl : (↑(e+1) : ℕ∞) ≤ (newton s g).order := by
    apply order_sum_ge
    intro a ha
    have ht : (↑(e+1) : ℕ∞) ≤ (g a).order + ↑(∑ i, a i) := by
      simpa using ((ENat.add_one_le_iff (ENat.natCast_ne_top _)).mpr (h a ha))
    have hT : (g a).order ≤ (liftT (I := I) (g a)).order := by
      rw [PowerSeries.order_eq_order, liftT, substAlgHom_apply]
      exact order_substitution (fun _ => constantCoeff_X _) _
    exact ht.trans ((add_le_add hT (order_basis_ge a)).trans le_order_mul)
  have := hl.trans he
  norm_cast at this
  omega

end Newton


section Dual
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
variable (p : ℕ) [hp : Fact p.Prime] [CharP k p]

include p in
theorem node_inj : Function.Injective (node k) := by
  intro i j h
  by_contra hne
  have he := order_node_sub (k := k) p hne
  rw [h, sub_self, PowerSeries.order_zero] at he
  exact ENat.natCast_ne_top _ he.symm

theorem dual_exists (j : ℕ) :
    ∃ w : ℕ → PowerSeries k, ∀ n ≤ j, w n * denom k j n = PowerSeries.X ^ S p j := by
  have h : ∀ n : ℕ, ∃ w : PowerSeries k, n ≤ j → w * denom k j n = PowerSeries.X ^ S p j := by
    intro n
    by_cases hn : n ≤ j
    · obtain ⟨w,hw⟩ := denom_dvd (k := k) p hn
      exact ⟨w, fun _ => (mul_comm ..).trans hw.symm⟩
    · exact ⟨0, fun h => (hn h).elim⟩
  choose w hw using h
  exact ⟨w,hw⟩

/-- Scaled Lagrange weights are integral. The scale is exactly the optimal
power of the uniformizer for this interval. -/
def dual (k : Type) [Field k] [CharP k p] (j : ℕ) : ℕ → PowerSeries k :=
  Classical.choose (dual_exists (k := k) p j)

theorem dual_orthogonal (j b : ℕ) :
    ∑ n ∈ range (j+1), dual p k j n * Bval k b n =
      if b = j then PowerSeries.X ^ S p j else 0 := by
  have hw := Classical.choose_spec (dual_exists (k := k) p j)
  rcases lt_trichotomy b j with h | heq | h
  · rw [ite_eq_right h.ne]
    let K := FractionRing (PowerSeries k)
    let f := algebraMap (PowerSeries k) K
    have hf : Function.Injective f := IsFractionRing.injective _ _
    let v := fun n => f (node k n)
    have hv : Function.Injective v := hf.comp (node_inj p)
    have hdeg : (Lagrange.nodal (range b) v).degree < ↑(range (j+1)).card := by
      rw [Lagrange.degree_nodal, card_range, card_range]
      exact_mod_cast (show b < j+1 by omega)
    have hl := Lagrange.coeff_eq_sum hv.injOn hdeg
    rw [card_range, Nat.add_sub_cancel, Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [Lagrange.natDegree_nodal,card_range]; exact h)] at hl
    apply hf
    rw [map_sum, map_zero]
    apply Eq.trans _ (show f (PowerSeries.X ^ S p j) * _ = 0 from
      (congrArg (f (PowerSeries.X ^ S p j) * ·) hl.symm).trans (mul_zero _))
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    have hn' : n ≤ j := Nat.le_of_lt_succ (mem_range.mp hn)
    have hd : f (denom k j n) ≠ 0 := by
      rw [map_ne_zero_iff f hf]
      intro hz
      have he := denom_order (k := k) p hn'
      rw [hz,PowerSeries.order_zero] at he
      exact ENat.natCast_ne_top _ he.symm
    have hev : Polynomial.eval (v n) (Lagrange.nodal (range b) v) = f (Bval k b n) := by
      rw [Lagrange.eval_nodal]
      change _ = f (∏ i ∈ range b, (node k n - node k i))
      simp [v]
    have hden : ∏ i ∈ (range (j+1)).erase n, (v n - v i) = f (denom k j n) := by
      simp [v,denom]
    rw [hev, hden, map_mul, ← hw n hn', map_mul]
    change f (dual p k j n) * _ = f (dual p k j n) * _ * _
    rw [mul_assoc, mul_comm (f (denom k j n)), div_mul_cancel₀ _ hd]
  · subst b
    rw [ite_eq_left rfl, sum_eq_single j]
    · have hj : Bval k j j = denom k j j := by
        unfold denom
        rw [range_add_one, erase_insert notMem_range_self]
        rfl
      rw [hj]
      exact hw _ le_rfl
    · intro n hn hne
      rw [Bval_zero (by have := mem_range.mp hn; omega), mul_zero]
    · simp
  · rw [ite_eq_right h.ne']
    apply sum_eq_zero
    intro n hn
    rw [Bval_zero (by have := mem_range.mp hn; omega), mul_zero]

def box (a : I → ℕ) := Fintype.piFinset (fun i => range (a i + 1))

def lagrange (a : I → ℕ) (F : MvPowerSeries (Option I) k) : PowerSeries k :=
  ∑ n ∈ box a, (∏ i, dual p k (a i) (n i)) * atNodes n F

theorem tensor_dual (a b : I → ℕ) :
    ∑ n ∈ box a, (∏ i, dual p k (a i) (n i)) * (∏ i, Bval k (b i) (n i)) =
      if b = a then PowerSeries.X ^ (∑ i, S p (a i)) else 0 := by
  simp only [box, ← prod_mul_distrib]
  rw [← prod_univ_sum (fun i => range (a i+1)) (fun i n => dual p k (a i) n * Bval k (b i) n)]
  simp_rw [dual_orthogonal]
  split
  next he => subst b; simp [prod_pow_eq_pow_sum]
  next he =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem lagrange_box (a : I → ℕ) (s : Finset (I → ℕ)) (g : (I → ℕ) → PowerSeries k) :
    lagrange p a (newton s g) =
      (if a ∈ s then g a else 0) * PowerSeries.X ^ (∑ i, S p (a i)) := by
  unfold lagrange newton
  simp only [map_sum, map_mul, atNodes_lift, atNodes_basis, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ b ∈ s, g b * (if b = a then PowerSeries.X ^ (∑ i, S p (a i)) else 0) := by
      apply sum_congr rfl
      intro b _
      rw [← tensor_dual p a b, mul_sum]
      apply sum_congr rfl
      intros
      ring
    _ = _ := by simp [mul_ite,ite_mul]

include p in
theorem newton_unique {s t : Finset (I → ℕ)} {g h : (I → ℕ) → PowerSeries k}
    (he : newton s g = newton t h) (a : I → ℕ) :
    (if a ∈ s then g a else 0) = (if a ∈ t then h a else 0) := by
  have hh := congrArg (lagrange p a) he
  rw [lagrange_box,lagrange_box] at hh
  exact mul_right_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) hh

end Dual


section Interpolation
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
variable (p : ℕ) [hp : Fact p.Prime] [CharP k p]

theorem S_sum (a : I → ℕ) : ∑ i, S p (a i) ≤ S p (∑ i, a i) := by
  classical
  generalize (univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (Nat.add_le_add_left ih _).trans (S_superadditive p _ _)

theorem interp_newton {s : Finset (I → ℕ)} {g : (I → ℕ) → PowerSeries k} {e : ℕ}
    (he : (newton s g).order ≤ e) :
    ∃ n : I → ℕ, ∑ i, n i ≤ e ∧ (atNodes n (newton s g)).order ≤ ↑(S p e) := by
  obtain ⟨a,ha,hg⟩ := newton_low he
  have hsum : ∑ i, a i ≤ e := by
    exact_mod_cast (le_add_self.trans hg : (↑(∑ i, a i) : ℕ∞) ≤ e)
  have hval : (lagrange p a (newton s g)).order ≤ ↑(S p e) := by
    rw [lagrange_box, ite_eq_left ha, PowerSeries.order_mul, PowerSeries.order_X_pow]
    have hfinite : (g a).order ≠ ⊤ :=
      ne_of_lt ((self_le_add_right ..).trans hg |>.trans_lt (by simp))
    let b := (g a).order.toNat
    have hb : (g a).order = ↑b := (ENat.natCast_toNat hfinite).symm
    rw [hb, ← Nat.cast_add] at hg ⊢
    norm_cast at hg ⊢
    exact (Nat.add_le_add (le_S p b) (S_sum p a)).trans
      ((S_superadditive p ..).trans ((S_strictMono p).monotone hg))
  by_contra! h
  have hhigh : ↑(S p e + 1) ≤ (lagrange p a (newton s g)).order := by
    rw [PowerSeries.order_eq_order]
    apply order_sum_ge
    intro n hn
    have hn' : ∑ i, n i ≤ e := (sum_le_sum (fun i _ =>
      Nat.le_of_lt_succ (mem_range.mp ((Fintype.mem_piFinset.mp hn) i)))).trans hsum
    apply le_trans _ le_order_mul
    apply le_trans _ le_add_self
    rw [← PowerSeries.order_eq_order, Nat.cast_add, Nat.cast_one]
    exact (ENat.add_one_le_iff (ENat.natCast_ne_top _)).mpr (h n hn')
  have := hhigh.trans hval
  norm_cast at this
  omega

theorem order_transfer {σ : Type} {F G : MvPowerSeries σ k} {e : ℕ}
    (h : (e : ℕ∞) < (F-G).order) (hG : G.order ≤ e) : F.order ≤ e := by
  by_contra! hf
  have hh : (e : ℕ∞) < (F + -(F-G)).order := by
    apply lt_of_lt_of_le _ min_order_le_add
    rw [order_neg]
    exact lt_min hf h
  rw [show F + -(F-G) = G by abel] at hh
  exact hh.not_ge hG

theorem trunc_error {σ : Type} [Finite σ] (F : MvPowerSeries σ k) (e : ℕ) :
    (e : ℕ∞) < (F - ↑(truncTotal (e+1) F)).order := by
  apply lt_of_lt_of_le (show (e : ℕ∞) < ↑(e+1) by exact_mod_cast Nat.lt_succ_self e)
  apply nat_le_order
  intro n hn
  rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal F hn, sub_self]

/-- Lemma 3.1, with an upper bound on the initial order. Only the jet through
degree S p e is needed for evaluation on the entire box. -/
theorem interp {G : MvPowerSeries (Option I) k} {e : ℕ} (he : G.order ≤ e) :
    ∃ n : I → ℕ, ∑ i, n i ≤ e ∧ (atNodes n G).order ≤ ↑(S p e) := by
  let P := truncTotal (S p e + 1) G
  have ht : ↑(S p e) < (G - ↑P).order := trunc_error G _
  have hP : (P : MvPowerSeries (Option I) k).order ≤ e := by
    have hneg : (e : ℕ∞) < (↑P - G).order := by
      rw [← neg_sub, order_neg]
      exact lt_of_le_of_lt (by exact_mod_cast le_S p e) ht
    exact order_transfer hneg he
  obtain ⟨s,g,hg⟩ := newton_exists P
  rw [hg] at hP
  obtain ⟨n,hn,hv⟩ := interp_newton p hP
  rw [← hg, PowerSeries.order_eq_order] at hv
  refine ⟨n,hn,?_⟩
  rw [PowerSeries.order_eq_order]
  refine order_transfer ?_ hv
  rw [← map_sub, atNodes, substAlgHom_apply]
  exact ht.trans_le (order_substitution (rowNodes_const (k := k) n) _)

end Interpolation

section Test
variable {k I J : Type} [Field k] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable (p : ℕ) [hp : Fact p.Prime] [CharP k p]

def normalized {A : Type} (a : A → ℕ) (i : Option A) : ℕ := (i.map a).getD 1

@[simp] theorem normalized_none {A : Type} (a : A → ℕ) : normalized a none = 1 := rfl
@[simp] theorem normalized_some {A : Type} (a : A → ℕ) (i : A) :
    normalized a (some i) = a i := rfl

def rankOne (k : Type) [Field k] (a : I → ℕ) (b : J → ℕ) (v : Grid (Option I) J) :
    PowerSeries k := node k (normalized a v.2 * normalized b v.1)

def arc (a : I → ℕ) (b : J → ℕ) (F : MvPowerSeries (Grid (Option I) J) k) :
    PowerSeries k := subst (rankOne k a b) F

theorem arc_comp (a : I → ℕ) (b : J → ℕ) (F : MvPowerSeries (Grid (Option I) J) k) :
    atNodes a (subst (cols (k := k) b) F) = arc a b F := by
  rw [atNodes, substAlgHom_apply, subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero (cols_const (k := k) b))
    (hasSubst_of_constantCoeff_zero (rowNodes_const (k := k) a)), arc]
  congr 1
  funext v
  rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero (rowNodes_const (k := k) a))]
  change atNodes a (formalMul (normalized b v.1) (X v.2 : MvPowerSeries (Option I) k)) = _
  have hm : ∀ n : ℕ, atNodes a (formalMul n (X v.2 : MvPowerSeries (Option I) k)) =
      formalMul n (node k (normalized a v.2)) := by
    intro n
    simp [formalMul,rowNodes,normalized]
  rw [hm,rankOne,node,node,formalMul_comp,mul_comm]

theorem test {F : MvPowerSeries (Grid (Option I) J) k} {d : ℕ} (hF : F.order ≤ d) :
    let h := depth p (Fintype.card J) d
    let D := bound p (Fintype.card I+1) h
    ∃ (a : I → ℕ) (w : Fin h → Option J),
      (∑ i, a i) ≤ D ∧ (arc a (digits p h w) F).order ≤ ↑(S p D) := by
  obtain ⟨w,hw⟩ := digit p F d _ hF (depth_spec p _ _)
  rw [Fintype.card_option] at hw
  obtain ⟨a,ha,hv⟩ := interp p hw
  rw [arc_comp] at hv
  exact ⟨a,w,ha,hv⟩

end Test


section Counting
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def Simplex (I : Type) [Fintype I] (d : ℕ) := {a : I → ℕ // ∑ i, a i ≤ d}

def slackEquiv (I : Type) [Fintype I] (d : ℕ) :
    Simplex I d ≃ {a : Option I → ℕ // ∑ i, a i = d} where
  toFun a := ⟨fun v => v.elim (d - ∑ i, a.val i) a.val, by
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel a.property⟩
  invFun a := ⟨fun i => a.val (some i), by
    have h := a.property
    rw [Fintype.sum_option] at h
    exact le_add_self.trans_eq h⟩
  left_inv _ := rfl
  right_inv a := by
    apply Subtype.ext
    funext v
    cases v with
    | some => rfl
    | none =>
      change d - ∑ i, a.val (some i) = a.val none
      have h := a.property
      rw [Fintype.sum_option] at h
      omega

def simplexEquiv (I : Type) [Fintype I] [DecidableEq I] (d : ℕ) :
    Simplex I d ≃ Sym (Option I) d :=
  (slackEquiv I d).trans (Sym.equivNatSumOfFintype (Option I) d).symm

instance (I : Type) [Fintype I] [DecidableEq I] (d : ℕ) : Fintype (Simplex I d) :=
  Fintype.ofEquiv _ (simplexEquiv I d).symm

theorem simplex_card (I : Type) [Fintype I] [DecidableEq I] (d : ℕ) :
    Fintype.card (Simplex I d) = (d + Fintype.card I).choose (Fintype.card I) := by
  rw [Fintype.card_congr (simplexEquiv I d), Sym.card_sym_eq_choose, Fintype.card_option,
    show Fintype.card I + 1 + d - 1 = d + Fintype.card I by omega, Nat.choose_symm_add]

theorem list_size (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] (D h : ℕ) :
    Fintype.card ((Fin h → Option J) × Simplex I D) =
      (Fintype.card J + 1)^h * (D + Fintype.card I).choose (Fintype.card I) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, simplex_card]

end Counting

section Dimension
variable {k I J σ : Type} [Field k] [Fintype I] [Fintype J] [Fintype σ]
variable [DecidableEq I] [DecidableEq J] [DecidableEq σ]

def polys (k σ : Type) [Field k] [Fintype σ] [DecidableEq σ] (d : ℕ) :
    (Simplex σ d → k) →ₗ[k] MvPolynomial σ k where
  toFun c := ∑ u, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm u.val) (c u)
  map_add' c e := by simp [sum_add_distrib]
  map_smul' r c := by simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, map_smul]

theorem polys_coeff {d : ℕ} (c : Simplex σ d → k) (u : Simplex σ d) :
    (polys k σ d c).coeff (Finsupp.equivFunOnFinite.symm u.val) = c u := by
  classical
  change (∑ v : Simplex σ d, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm v.val) (c v)).coeff (Finsupp.equivFunOnFinite.symm u.val) = _
  rw [MvPolynomial.coeff_sum, sum_eq_single u]
  · simp [MvPolynomial.coeff_monomial]
  · intro v _ hv
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    exact fun he => hv (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective he))
  · simp

theorem polys_degree {d : ℕ} (c : Simplex σ d → k) :
    (polys k σ d c).totalDegree ≤ d := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro u _
  apply (MvPolynomial.totalDegree_monomial_le _ _).trans
  change (Finsupp.equivFunOnFinite.symm u.val).degree ≤ d
  rw [Finsupp.degree_eq_sum]
  exact u.property

abbrev Tests (I J : Type) (N : ℕ) := ((I → Fin N) × (J → Fin N)) × Fin N

def constraints (k I J : Type) [Field k] [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (d N : ℕ) :
    (Simplex (Grid (Option I) J) d → k) →ₗ[k] (Tests I J N → k) :=
  LinearMap.pi fun z => (PowerSeries.coeff z.2.val).comp
    ((MvPolynomial.aeval (rankOne k (fun i => (z.1.1 i).val)
      (fun j => (z.1.2 j).val))).toLinearMap.comp (polys k _ d))

variable (p : ℕ) [hp : Fact p.Prime] [CharP k p]

def reduceIndex (l : ℕ) (a : I → ℕ) (i : I) : Fin (p^l) :=
  ⟨a i % p^l, Nat.mod_lt _ (pow_pos hp.out.pos l)⟩

theorem normalized_mod (l : ℕ) (a : I → ℕ) (v : Option I) :
    Nat.ModEq (p^l) (normalized a v)
      (normalized (fun i => (reduceIndex p l a i).val) v) := by
  cases v <;> simp [Nat.ModEq, reduceIndex]

def jetIdeal (k : Type) [Field k] (N : ℕ) : Ideal (PowerSeries k) :=
  Ideal.span {PowerSeries.X ^ N}

theorem node_mod (l : ℕ) {n m : ℕ} (he : Nat.ModEq (p^l) n m) :
    Ideal.Quotient.mk (jetIdeal k (p^l)) (node k n) =
    Ideal.Quotient.mk (jetIdeal k (p^l)) (node k m) := by
  let q := Ideal.Quotient.mk (jetIdeal k (p^l))
  have hq : q ((PowerSeries.X : PowerSeries k) ^ (p^l)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hu : q ((1 + (PowerSeries.X : PowerSeries k)) ^ (p^l)) = 1 := by
    let : CharP (PowerSeries k) p := seriesChar p
    rw [add_pow_char_pow, one_pow, map_add, hq, map_one,add_zero]
  have hr (a : ℕ) : q (node k a) = q (node k (a % p^l)) := by
    unfold node formalMul
    conv_lhs => rw [← Nat.mod_add_div a (p^l), pow_add, pow_mul]
    rw [map_sub,map_mul,map_pow q _ (a / p^l), hu,one_pow,mul_one, ← map_sub]
  exact (hr n).trans ((congrArg (fun a => q (node k a)) (show n % p^l = m % p^l from he)).trans
    (hr m).symm)

theorem arc_mod (l : ℕ) (a : I → ℕ) (b : J → ℕ)
    (P : MvPolynomial (Grid (Option I) J) k) :
    Ideal.Quotient.mk (jetIdeal k (p^l)) (arc a b (↑P : MvPowerSeries (Grid (Option I) J) k)) =
    Ideal.Quotient.mk (jetIdeal k (p^l))
      (arc (fun i => (reduceIndex p l a i).val) (fun j => (reduceIndex p l b j).val)
        (↑P : MvPowerSeries (Grid (Option I) J) k)) := by
  let q := Ideal.Quotient.mkₐ k (jetIdeal k (p^l))
  have he : q.comp (MvPolynomial.aeval (rankOne k a b)) =
      q.comp (MvPolynomial.aeval (rankOne k (fun i => (reduceIndex p l a i).val)
        (fun j => (reduceIndex p l b j).val))) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact node_mod p l ((normalized_mod p l a v.2).mul (normalized_mod p l b v.1))
  rw [arc, arc, subst_coe, subst_coe]
  exact DFunLike.congr_fun he P

/-- The dimension obstruction, for all normalized arcs with unbounded multipliers.
The initial-order adjustment is made separately, without a claim that it preserves
the upper bound on total degree. -/
theorem full_lower_bound (d l : ℕ)
    (h : (p^l)^(Fintype.card I + Fintype.card J + 1) <
      (d + (Fintype.card I+1)*(Fintype.card J+1)).choose
        ((Fintype.card I+1)*(Fintype.card J+1))) :
    ∃ P : MvPolynomial (Grid (Option I) J) k,
      P ≠ 0 ∧ P.totalDegree ≤ d ∧
      ∀ (a : I → ℕ) (b : J → ℕ), PowerSeries.X ^ (p^l) ∣
        arc a b (P : MvPowerSeries (Grid (Option I) J) k) := by
  let N := p^l
  let V := Grid (Option I) J
  let L := constraints k I J d N
  have hd : Module.finrank k (Tests I J N → k) < Module.finrank k (Simplex V d → k) := by
    rw [Module.finrank_pi, Module.finrank_pi, simplex_card]
    simp only [V, Grid, Tests, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_option, ← pow_add, ← pow_succ]
    simpa [N, mul_comm (Fintype.card J + 1) (Fintype.card I + 1)] using h
  obtain ⟨c,hc,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hd)
  let P := polys k V d c
  refine ⟨P, ?_, polys_degree c, ?_⟩
  · intro hz
    apply hne
    funext u
    have hu := polys_coeff c u
    change P.coeff _ = c u at hu
    rw [hz, AddMonoidAlgebra.coeff_zero] at hu
    exact hu.symm
  · intro a b
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mk (jetIdeal k (p^l)) (arc a b (P : MvPowerSeries V k)) = 0
    rw [arc_mod p l a b P]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    have hz := congrFun (LinearMap.mem_ker.mp hc) ((reduceIndex p l a,reduceIndex p l b),⟨i,hi⟩)
    rw [arc,subst_coe]
    exact hz

theorem full_lower_bound_order (d l : ℕ)
    (h : (p^l)^(Fintype.card I + Fintype.card J + 1) <
      (d + (Fintype.card I+1)*(Fintype.card J+1)).choose
        ((Fintype.card I+1)*(Fintype.card J+1))) :
    ∃ Q : MvPolynomial (Grid (Option I) J) k,
      (Q : MvPowerSeries (Grid (Option I) J) k).order = d ∧
      ∀ (a : I → ℕ) (b : J → ℕ), PowerSeries.X ^ (p^l) ∣
        arc a b (Q : MvPowerSeries (Grid (Option I) J) k) := by
  obtain ⟨P,hP,hdeg,hvan⟩ := full_lower_bound (k := k) p d l h
  let F : MvPowerSeries (Grid (Option I) J) k := P
  obtain ⟨m,hm⟩ := MvPolynomial.support_nonempty.mpr hP
  have hm' : coeff m F ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hmd : m.degree ≤ d := (MvPolynomial.le_totalDegree hm).trans hdeg
  have ho : F.order ≤ d := (order_le hm').trans (by exact_mod_cast hmd)
  let t := d - F.order.toNat
  let v : Grid (Option I) J := (none,none)
  refine ⟨MvPolynomial.X v ^ t * P, ?_, ?_⟩
  · rw [MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_X, order_mul,
      X_pow_eq, order_monomial_of_ne_zero one_ne_zero, Finsupp.degree_single]
    change (t : ℕ∞) + F.order = _
    have ht : F.order ≠ ⊤ := ne_of_lt (ho.trans_lt (by simp))
    have hd := ENat.toNat_le_toNat ho (by simp)
    rw [ENat.toNat_natCast] at hd
    conv_lhs => rhs; rw [← ENat.natCast_toNat ht]
    rw [← Nat.cast_add,Nat.sub_add_cancel hd]
  · intro a b
    have hh := hvan a b
    rw [arc, subst_coe] at hh ⊢
    rw [map_mul]
    exact dvd_mul_of_dvd_right hh _

end Dimension


section Growth
open Real
variable (p : ℕ) [hp : Fact p.Prime]

theorem S_real_bound (D : ℕ) :
    (S p D : ℝ) ≤ (1 / log 2 + 1 / log p) * D * log (2 + D) := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0:ℝ) < p := by linarith
  have hh : (Nat.log p D : ℝ) * log p ≤ log (2+D) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    by_cases hD : D = 0
    · simp [hD]
    have := Nat.pow_log_le_self p hD
    exact_mod_cast this.trans (Nat.le_add_left D 2)
  have h2 : log 2 ≤ log (2+D) := Real.log_le_log (by norm_num) (by simp)
  have h2p := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hp' := Real.log_pos hp1
  calc
    _ ≤ D * (1 + (Nat.log p D : ℝ)) := by exact_mod_cast S_log_bound p D
    _ ≤ D * (log (2+D) / log 2 + log (2+D) / log p) :=
      mul_le_mul_of_nonneg_left (add_le_add ((one_le_div h2p).mpr h2)
        ((le_div_iff₀ hp').mpr hh)) (by positivity)
    _ = _ := by ring

theorem denominator_pos (t : ℕ) : 0 < log (1 / theta p (t+1)) := by
  obtain ⟨h₀,h₁⟩ := theta_bounds p t
  exact Real.log_pos ((one_lt_div h₀).mpr h₁)

theorem depth_le (t : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (depth p t d : ℝ) ≤ 1 + log d / log (1 / theta p (t+1)) := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hL := denominator_pos p t
  generalize hh : depth p t d = n
  cases n with
  | zero =>
    exact le_trans (by norm_num : ((0:ℕ):ℝ) ≤ 1)
      (le_add_of_nonneg_right (div_nonneg (Real.log_nonneg hd1) hL.le))
  | succ n =>
    have hmin : 1 ≤ theta p (t+1)^n * d := by
      apply le_of_not_gt
      apply Nat.find_min (depth_exists p t d)
      change n < depth p t d
      omega
    have hθ := (theta_bounds p t).1
    have hl := Real.log_nonneg hmin
    rw [Real.log_mul (by positivity) hd0.ne', Real.log_pow] at hl
    rw [Nat.cast_succ, add_comm, add_le_add_iff_left, le_div_iff₀ hL, one_div, log_inv]
    linarith

def beta (p s : ℕ) : ℝ := Real.log p / Real.log (1 / theta p s)

theorem beta_pos (t : ℕ) : 0 < beta p (t+1) :=
  div_pos (Real.log_pos (by exact_mod_cast hp.out.one_lt)) (denominator_pos p t)

theorem bound_power (r t : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (bound p r (depth p t d) : ℝ) ≤ r * (p : ℝ) * (d : ℝ) ^ beta p (t+1) := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0:ℝ) < p := by linarith
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have he : (p : ℝ) ^ (Real.log d / Real.log (1 / theta p (t+1))) =
      (d : ℝ) ^ beta p (t+1) := by
    rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hd0, beta]
    congr 1
    ring
  calc
    _ ≤ (r : ℝ) * (p : ℝ) ^ depth p t d := by
      exact_mod_cast Nat.mul_le_mul_left r (Nat.sub_le (p ^ depth p t d) 1)
    _ = r * (p : ℝ) ^ (depth p t d : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ r * (p : ℝ) ^ (1 + log d / log (1 / theta p (t+1))) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1.le (depth_le p t hd))
        (by positivity)
    _ = _ := by rw [Real.rpow_add hp0,Real.rpow_one,he,mul_assoc]

/-- A pointwise O-constant, uniform for all positive initial orders. -/
theorem test_growth (r t : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (S p (bound p r (depth p t d)) : ℝ) ≤
      ((1 / log 2 + 1 / log p) * (r * (p : ℝ)) *
        (log (2 + r * (p : ℝ)) / log 2 + beta p (t+1))) *
      ((d : ℝ) ^ beta p (t+1) * log (2+d)) := by
  let D := bound p r (depth p t d)
  let b := beta p (t+1)
  have hb : 0 < b := beta_pos p t
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hlp := Real.log_pos hp'
  have hl2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hD : (D : ℝ) ≤ r * (p : ℝ) * (d : ℝ)^b := bound_power p r t hd
  have hlog : log (2+D) ≤ (log (2 + r * (p : ℝ)) / log 2 + b) * log (2+d) := by
    have hx : (1:ℝ) ≤ (d : ℝ)^b := Real.one_le_rpow hd' hb.le
    have hy : 2+(D:ℝ) ≤ (2 + r * (p : ℝ)) * (d : ℝ)^b := by linarith
    apply (Real.log_le_log (by positivity) hy).trans
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hd0, add_mul]
    apply add_le_add
    · have hnon := Real.log_nonneg (by linarith [show 0 ≤ r * (p:ℝ) by positivity] :
        (1:ℝ) ≤ 2+r*(p:ℝ))
      have hle := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2+d by simp)
      exact le_trans (le_of_eq (div_mul_cancel₀ _ hl2.ne').symm)
        (mul_le_mul_of_nonneg_left hle (div_nonneg hnon hl2.le))
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log hd0 (by linarith)) hb.le
  apply (S_real_bound p D).trans
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hD (by positivity)) hlog
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D])) (by positivity))
  dsimp [b]
  exact le_of_eq (by ring)

theorem theta_4_11 : theta 11 4 = 34/44 := by norm_num [theta]

set_option exponentiation.threshold 1100 in
theorem beta_4_11 :
    9.300 < Real.log 11 / Real.log (44 / 34) ∧ Real.log 11 / Real.log (44 / 34) < 9.301 := by
  have hl := Real.log_pos (show (1:ℝ) < 44/34 by norm_num)
  have h₁ : (44/34 : ℝ)^93 < 11^10 := by norm_num
  have h₂ : (11 : ℝ)^103 < (44/34)^958 := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    exact_mod_cast (by decide : (11:ℕ)^103 * 34^958 < 44^958)
  have hl₁ := Real.log_lt_log (by positivity) h₁
  have hl₂ := Real.log_lt_log (by positivity) h₂
  rw [Real.log_pow, Real.log_pow] at hl₁ hl₂
  norm_num at hl₁ hl₂
  rw [lt_div_iff₀ hl, div_lt_iff₀ hl]
  constructor <;> linarith

end Growth


section Matrix
variable {k : Type} [Field k] {r s : ℕ}

def gridEquiv (r s : ℕ) :
    Fin (r+1) × Fin (s+1) ≃ Grid (Option (Fin r)) (Fin s) :=
  ((finSuccEquiv r).prodCongr (finSuccEquiv s)).trans (Equiv.prodComm _ _)

def inBlocks (F : MvPowerSeries (Fin (r+1) × Fin (s+1)) k) :
    MvPowerSeries (Grid (Option (Fin r)) (Fin s)) k :=
  subst (fun v => X (gridEquiv r s v)) F

theorem inBlocks_order (F : MvPowerSeries (Fin (r+1) × Fin (s+1)) k) :
    (inBlocks F).order = F.order := by
  let e := gridEquiv r s
  let f := fun v => (X (e v) : MvPowerSeries _ k)
  let g := fun u => (X (e.symm u) : MvPowerSeries _ k)
  have hf : ∀ v, constantCoeff (f v) = 0 := fun _ => constantCoeff_X _
  have hg : ∀ u, constantCoeff (g u) = 0 := fun _ => constantCoeff_X _
  have he : subst g (subst f F) = F := by
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hf)
      (hasSubst_of_constantCoeff_zero hg)]
    have h : (fun v => subst g (f v)) = X := by
      funext v
      rw [show f v = X (e v) from rfl, subst_X (hasSubst_of_constantCoeff_zero hg)]
      simp [g]
    rw [h, subst_self]; rfl
  exact le_antisymm ((order_substitution hg (subst f F)).trans_eq (congrArg order he))
    (order_substitution hf F)

def matrixArc (a : Fin (r+1) → ℕ) (b : Fin (s+1) → ℕ)
    (F : MvPowerSeries (Fin (r+1) × Fin (s+1)) k) : PowerSeries k :=
  subst (fun v => node k (a v.1 * b v.2)) F

theorem matrixArc_eq (a : Fin r → ℕ) (b : Fin s → ℕ)
    (F : MvPowerSeries (Fin (r+1) × Fin (s+1)) k) :
    matrixArc (normalized a ∘ finSuccEquiv r) (normalized b ∘ finSuccEquiv s) F =
      arc a b (inBlocks F) := by
  have hn : ∀ v, constantCoeff (rankOne k a b v) = 0 := fun _ => node_const _
  rw [arc,inBlocks, subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero (a := fun v => (X (gridEquiv r s v) :
      MvPowerSeries _ k)) (fun _ => constantCoeff_X _)) (hasSubst_of_constantCoeff_zero hn)]
  simp_rw [subst_X (hasSubst_of_constantCoeff_zero hn)]
  rfl

variable (p : ℕ) [hp : Fact p.Prime] [CharP k p]

/-- Theorem 1.1 in matrix indexing. Parameters r,s count the rows and columns
after the first. No ordering assumption on the two positive dimensions is needed. -/
theorem rt_a1_main {F : MvPowerSeries (Fin (r+1) × Fin (s+1)) k} {d : ℕ}
    (hF : F.order ≤ d) :
    let h := depth p s d
    let D := (r+1) * (p^h-1)
    ∃ (a : Fin (r+1) → ℕ) (b : Fin (s+1) → ℕ) (w : Fin h → Option (Fin s)),
      a 0 = 1 ∧ b 0 = 1 ∧ (∑ i : Fin r, a i.succ) ≤ D ∧
      (∀ j : Fin s, b j.succ = digits p h w j) ∧ (matrixArc a b F).order ≤ ↑(S p D) := by
  have ht := test p ((inBlocks_order F).le.trans hF)
  dsimp only at ht
  rw [Fintype.card_fin s, Fintype.card_fin r] at ht
  obtain ⟨a,w,ha,hv⟩ := ht
  refine ⟨normalized a ∘ finSuccEquiv r,
    normalized (digits p (depth p s d) w) ∘ finSuccEquiv s, w, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simpa [bound] using ha
  · simp
  · rw [matrixArc_eq]
    exact hv

end Matrix


section LowerGrowth
variable (p : ℕ) [hp : Fact p.Prime]

/-- Use the largest admissible level, with an explicit loss for rounding to a
power of p. Here m is the number of entries and q the number of free
multipliers plus one. -/
theorem lower_level {m q d : ℕ} (hm : 0 < m) (hq : 0 < q) (hd : 1 ≤ d) :
    ∃ l : ℕ, (p^l)^q < (d+m).choose m ∧
      (d:ℝ)^((m:ℝ)/q) ≤ ((m.factorial : ℝ)^((q:ℝ)⁻¹) * p) * (p^l : ℕ) := by
  let c := (d+m).choose m
  have hc : 1 < c := calc
    1 < m+1 := by omega
    _ = (m+1).choose m := (Nat.choose_succ_self_right m).symm
    _ ≤ _ := Nat.choose_le_choose m (by omega : m+1 ≤ d+m)
  let l := Nat.log (p^q) (c-1)
  have hb : 1 < p^q := one_lt_pow₀ hp.out.one_lt hq.ne'
  have hpq : (p^l)^q = (p^q)^l := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hlo : (p^l)^q < c := by
    rw [hpq]
    exact lt_of_le_of_lt (Nat.pow_log_le_self _ (by omega : c-1 ≠ 0)) (by omega)
  refine ⟨l,hlo,?_⟩
  have hhi : c ≤ (p^l*p)^q := by
    rw [mul_pow,hpq,← pow_succ]
    have hlt : c-1 < (p^q)^(l+1) := Nat.lt_pow_succ_log_self hb (c-1)
    omega
  have hpow : d^m ≤ m.factorial * (p^l*p)^q := calc
    _ ≤ (d+m+1-m)^m := Nat.pow_le_pow_left (by omega) _
    _ ≤ (d+m).descFactorial m := Nat.pow_sub_le_descFactorial ..
    _ = m.factorial * c := Nat.descFactorial_eq_factorial_mul_choose ..
    _ ≤ _ := Nat.mul_le_mul_left _ hhi
  have hr : (d:ℝ)^m ≤ (m.factorial:ℝ) * (((p^l:ℕ):ℝ) * p)^q := by exact_mod_cast hpow
  have hq0 : (0:ℝ) < q := by positivity
  have hx := Real.rpow_le_rpow (by positivity) hr (inv_nonneg.mpr hq0.le)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_natCast (((p^l:ℕ):ℝ) * p), Real.rpow_rpow_inv (by positivity) hq0.ne'] at hx
  rw [div_eq_mul_inv]
  exact hx.trans_eq (by ring)

theorem worst_order {k I J : Type} [Field k] [CharP k p]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {d : ℕ} (hd : 1 ≤ d) :
    let m := (Fintype.card I+1)*(Fintype.card J+1)
    let q := Fintype.card I + Fintype.card J + 1
    ∃ (Q : MvPolynomial (Grid (Option I) J) k) (l : ℕ),
      (Q : MvPowerSeries (Grid (Option I) J) k).order = d ∧
      (d:ℝ)^((m:ℝ)/q) ≤ ((m.factorial : ℝ)^((q:ℝ)⁻¹) * p) * (p^l : ℕ) ∧
      ∀ (a : I → ℕ) (b : J → ℕ), ↑(p^l : ℕ) ≤
        (arc a b (Q : MvPowerSeries (Grid (Option I) J) k)).order := by
  obtain ⟨l,hl,hb⟩ := lower_level p
    (show 0 < (Fintype.card I+1)*(Fintype.card J+1) by positivity)
    (show 0 < Fintype.card I + Fintype.card J + 1 by positivity) hd
  obtain ⟨Q,hQ,hv⟩ := full_lower_bound_order (k := k) (I := I) (J := J) p d l hl
  refine ⟨Q,l,hQ,hb,fun a b => ?_⟩
  obtain ⟨u,hu⟩ := hv a b
  rw [hu, PowerSeries.order_mul, PowerSeries.order_X_pow]
  exact self_le_add_right ..

end LowerGrowth


section Jets
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
variable (p : ℕ) [hp : Fact p.Prime] [CharP k p]

theorem newton_jet_exists (F : MvPowerSeries (Option I) k) (e : ℕ) :
    ∃ s g, (e : ℕ∞) < (F - newton s g).order := by
  obtain ⟨s,g,he⟩ := newton_exists (truncTotal (e+1) F)
  exact ⟨s,g,he ▸ trunc_error F e⟩

theorem lagrange_high {F : MvPowerSeries (Option I) k} {d : ℕ}
    (hd : (d : ℕ∞) ≤ F.order) (a : I → ℕ) : ↑d ≤ (lagrange p a F).order := by
  rw [PowerSeries.order_eq_order]
  apply order_sum_ge
  intro n _
  apply le_trans _ le_order_mul
  apply le_trans _ le_add_self
  rw [atNodes,substAlgHom_apply]
  exact hd.trans (order_substitution (rowNodes_const (k := k) n) F)

theorem lagrange_filtered {F : MvPowerSeries (Option I) k} {d : ℕ}
    (hd : (d : ℕ∞) ≤ F.order) (a : I → ℕ) :
    (d : ℕ∞) + ↑(∑ i, S p (a i)) ≤ (lagrange p a F).order + ↑(∑ i, a i) := by
  let n := d + ∑ i, S p (a i)
  let P := truncTotal (n+1) F
  let G : MvPowerSeries (Option I) k := P
  have hr : (n : ℕ∞) ≤ (F-G).order := (trunc_error F n).le
  have hG : (d : ℕ∞) ≤ G.order := by
    rw [show G = F + -(F-G) by abel]
    apply le_trans _ min_order_le_add
    rw [order_neg]
    exact le_min hd (le_trans (by exact_mod_cast (Nat.le_add_right d (∑ i, S p (a i)))) hr)
  have hres := lagrange_high p hr a
  have hpoly : (n : ℕ∞) ≤ (lagrange p a G).order + ↑(∑ i, a i) := by
    obtain ⟨s,g,he,hg⟩ := newton_filtered P hG
    change G = _ at he
    rw [he,lagrange_box,PowerSeries.order_mul,PowerSeries.order_X_pow,add_right_comm]
    unfold n
    rw [Nat.cast_add]
    apply add_le_add _ le_rfl
    split
    next ha => exact hg _ ha
    next => simp
  have he : lagrange p a F = lagrange p a G + lagrange p a (F-G) := by
    simp only [lagrange,map_sub,mul_sub,sum_sub_distrib]
    abel
  rw [he, ← Nat.cast_add]
  apply le_trans _ (add_le_add_left (PowerSeries.min_order_le_order_add _ _) _)
  rw [← min_add_add_right]
  exact le_min hpoly (hres.trans (self_le_add_right ..))

include p in
/-- Two finite Newton expansions agreeing through degree e have the same
coefficient of T^b at every index a with b + |a| ≤ e. -/
theorem newton_jet_unique {s t : Finset (I → ℕ)} {g h : (I → ℕ) → PowerSeries k}
    {e : ℕ} (he : (e : ℕ∞) < (newton s g - newton t h).order)
    (a : I → ℕ) (b : ℕ) (hb : b + ∑ i, a i ≤ e) :
    PowerSeries.coeff b (if a ∈ s then g a else 0) =
      PowerSeries.coeff b (if a ∈ t then h a else 0) := by
  have hd : (↑(e+1) : ℕ∞) ≤ (newton s g - newton t h).order := by
    simpa using (ENat.add_one_le_iff (ENat.natCast_ne_top _)).mpr he
  have hv := lagrange_filtered p hd a
  have heq : lagrange p a (newton s g - newton t h) =
      lagrange p a (newton s g) - lagrange p a (newton t h) := by
    simp only [lagrange,map_sub,mul_sub,sum_sub_distrib]
  rw [heq,lagrange_box,lagrange_box,← sub_mul,PowerSeries.order_mul,PowerSeries.order_X_pow,
    add_right_comm _ (↑(∑ i, S p (a i)) : ℕ∞) _, ENat.add_le_add_iff_right (by simp)] at hv
  rw [← sub_eq_zero, ← map_sub]
  apply PowerSeries.coeff_of_lt_order
  apply (ENat.add_lt_add_iff_right (ENat.natCast_ne_top (∑ i, a i))).mp
  apply lt_of_lt_of_le _ hv
  exact_mod_cast Nat.lt_succ_of_le hb

end Jets


section SharpExample
variable {k I : Type} [Field k] [Fintype I]

def sharpSeries (k : Type) [Field k] (i : I) (e : ℕ) : MvPowerSeries (Option I) k :=
  B e (X none) (X (some i))

theorem sharpSeries_order (i : I) (e : ℕ) : (sharpSeries k i e).order = ↑e := by
  let u : Option I → PowerSeries k := fun v => v.elim 0 (fun _ => PowerSeries.X)
  have h : ∀ v, constantCoeff (u v) = 0 := by
    intro v
    cases v
    · exact map_zero _
    · exact constantCoeff_X ()
  apply le_antisymm
  · apply (order_substitution h (sharpSeries k i e)).trans
    have hu := hasSubst_of_constantCoeff_zero h
    rw [← substAlgHom_apply hu]
    have he : substAlgHom hu (sharpSeries k i e) = PowerSeries.X ^ e := by
      simp only [sharpSeries,B,map_prod,map_sub,formalMul,map_pow,map_add,map_one,substAlgHom_X]
      simp [u]
    rw [he, ← PowerSeries.order_eq_order, PowerSeries.order_X_pow]
  · rw [sharpSeries, B]
    apply le_trans _ (le_order_prod ..)
    calc
      _ = ∑ _j ∈ range e, (1 : ℕ∞) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro j _
        rw [one_le_order_iff_constCoeff_eq_zero]
        simp [formalMul]

theorem sharpSeries_eval (i : I) (e : ℕ) (n : I → ℕ) :
    atNodes n (sharpSeries k i e) = Bval k e (n i) := by
  simp only [sharpSeries, Bval, B, map_prod, map_sub, formalMul, map_pow, map_add, map_one,
    atNodes_X, rowNodes, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some]
  simp [node]

theorem interp_sharp (p : ℕ) [Fact p.Prime] [CharP k p] (i : I) (e : ℕ) :
    (sharpSeries k i e).order = ↑e ∧
    (∀ n : I → ℕ, ↑(S p e) ≤ (atNodes n (sharpSeries k i e)).order) ∧
    ∃ n : I → ℕ, (∑ j, n j) = e ∧ (atNodes n (sharpSeries k i e)).order = ↑(S p e) := by
  classical
  refine ⟨sharpSeries_order i e, fun n => ?_, Pi.single i e, by simp, ?_⟩
  · rw [sharpSeries_eval]
    rcases lt_or_ge (n i) e with h | h
    · rw [Bval_zero h,PowerSeries.order_zero]; exact le_top
    · obtain ⟨he,hl⟩ := sharpness (k := k) p h
      rw [he]; exact_mod_cast hl
  · rw [sharpSeries_eval, Pi.single_eq_same, sharpness_eq p]

end SharpExample

section DigitDetails
variable {k I J : Type} [Field k] [Fintype I] [Fintype J] [DecidableEq J]
variable (p : ℕ) [hp : Fact p.Prime]

theorem dropBudget_floor (t d : ℕ) :
    dropBudget p t d = ⌊theta p (t+1) * d⌋₊ := by
  have hp0 := hp.out.pos
  have ht := (theta_bounds p t).1
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  refine ⟨dropBudget_le p t d,?_⟩
  simp only [theta,Nat.add_sub_cancel,div_mul_eq_mul_div]
  rw [div_lt_iff₀ (by positivity)]
  have he : (t*p+1)*d < (dropBudget p t d + 1) * ((t+1)*p) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  exact_mod_cast he

theorem digits_injective (h : ℕ) : Function.Injective (digits (J := J) p h) := by
  induction h with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ h ih =>
    intro u v he
    have hd (c : Option J) (j : J) : digitValue c j < p := by
      unfold digitValue
      split <;> have := hp.out.one_lt <;> omega
    have he₀ (j : J) : digitValue (u 0) j = digitValue (v 0) j := by
      have hn := congrArg (· % p) (congrFun he j)
      simpa only [digits, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd _ _)] using hn
    have hh : u 0 = v 0 := by
      cases hu : u 0 with
      | some j =>
        have := he₀ j
        simp [hu,digitValue] at this
        exact this
      | none =>
        cases hv : v 0 with
        | none => rfl
        | some j =>
          have := he₀ j
          simp [hu,hv,digitValue] at this
    have ht : (fun i : Fin h => u i.succ) = (fun i : Fin h => v i.succ) := by
      apply ih
      funext j
      have := congrFun he j
      simp only [digits,hh,add_right_inj,Nat.mul_right_inj hp.out.ne_zero] at this
      exact this
    funext i
    exact Fin.cases hh (fun j => congrFun ht j) i

theorem group_reconstruction (F : MvPowerSeries (Grid I J) k) (m : Grid I J →₀ ℕ) :
    coeff m F = coeff (unpack p m) (groupSeries (residue hp.out.pos m) F) := by
  change coeff m F = coeff (pack (residue hp.out.pos m) (unpack p m)) F
  rw [pack_unpack]

theorem depth_minimal {t d j : ℕ} (hj : j < depth p t d) :
    1 ≤ theta p (t+1)^j * d :=
  le_of_not_gt (Nat.find_min (depth_exists p t d) hj)

theorem beta_4_11_explicit : 9.300 < beta 11 4 ∧ beta 11 4 < 9.301 := by
  rw [beta,theta_4_11,show (1:ℝ) / (34/44) = 44/34 by norm_num]
  exact beta_4_11

end DigitDetails


section Decomposition
variable {k I J : Type} [Field k] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable (p : ℕ) [hp : Fact p.Prime]

/-- Coefficient definition of X^l H(X^p,Y), leaving each Y exponent unchanged. -/
def inflate (l : I → Fin p) (H : MvPowerSeries (Grid I J) k) :
    MvPowerSeries (Grid I J) k :=
  fun m => if residue hp.out.pos m = l then coeff (unpack p m) H else 0

theorem group_sum (F : MvPowerSeries (Grid I J) k) :
    F = ∑ l : I → Fin p, inflate p l (groupSeries l F) := by
  ext m
  rw [map_sum, sum_eq_single (residue hp.out.pos m)]
  · simpa only [coeff_apply,inflate,↓reduceIte] using group_reconstruction p F m
  · intro l _ hl
    exact ite_eq_right hl.symm
  · simp

/-- Ordinary polynomial formulation of the degree-e change of coordinates. -/
def linearVars (k : Type) [Field k] (c : Option J) (v : Grid I J) :
    MvPolynomial (Grid I J) k :=
  if v.1 = c ∧ c ≠ none then MvPolynomial.X v + MvPolynomial.X (none,v.2)
  else MvPolynomial.X v

theorem homogeneous_digit {P : MvPolynomial (Grid I J) k} {e : ℕ}
    (hP : P.IsHomogeneous e) (h : P ≠ 0) :
    ∃ (c : Option J) (n : Grid I J →₀ ℕ),
      (MvPolynomial.aeval (linearVars k c) P).coeff n ≠ 0 ∧
      n.degree = e ∧ e ≤ (Fintype.card J + 1) * block n none := by
  obtain ⟨c,n,hn,he,hb⟩ := linear_change hP h
  refine ⟨c,n,?_,he,hb⟩
  have heq : ((MvPolynomial.aeval (linearVars k c) P : MvPolynomial (Grid I J) k) :
      MvPowerSeries (Grid I J) k) =
      subst (translate (0 : k) c) (P : MvPowerSeries (Grid I J) k) := by
    rw [subst_coe]
    let f : MvPolynomial (Grid I J) k →ₐ[k] MvPowerSeries (Grid I J) k :=
      MvPolynomial.aeval X
    have hh : f.comp (MvPolynomial.aeval (linearVars k c)) =
        MvPolynomial.aeval (translate (0 : k) c) := by
      apply MvPolynomial.algHom_ext
      intro v
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      by_cases hv : v.1 = c ∧ c ≠ none <;>
        simp [linearVars,translate,hv,f]
    have heval : ∀ Q : MvPolynomial (Grid I J) k, f Q = (Q : MvPowerSeries (Grid I J) k) := by
      intro Q
      change MvPolynomial.aeval X Q = _
      rw [← subst_coe, subst_self]; rfl
    rw [← heval, ← AlgHom.comp_apply, hh]
  rw [← heq, MvPolynomial.coeff_coe] at hn
  exact hn

end Decomposition

section Determinant
variable (p : ℕ) [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p]

theorem determinant_survives :
    node k 1 * node k (p*p) - node k p * node k p =
      PowerSeries.X^(1+p^2) - PowerSeries.X^(2*p) ∧
    node k 1 * node k (p*p) - node k p * node k p ≠ 0 := by
  let : CharP (PowerSeries k) p := seriesChar p
  have he : node k 1 * node k (p*p) - node k p * node k p =
      PowerSeries.X^(1+p^2) - PowerSeries.X^(2*p) := by
    have h1 : node k p = PowerSeries.X^p := by
      simpa [node] using formalMul_prime_pow p 1 (PowerSeries.X : PowerSeries k)
    have h2 : node k (p*p) = PowerSeries.X^(p^2) := by
      rw [← pow_two]; exact formalMul_prime_pow p _ _
    rw [h1,h2,show node k 1 = PowerSeries.X from formalMul_one _, pow_add, pow_one,
      two_mul, pow_add]
  refine ⟨he,?_⟩
  rw [he, sub_ne_zero]
  intro h
  have hv := congrArg PowerSeries.order h
  rw [PowerSeries.order_X_pow, PowerSeries.order_X_pow, Nat.cast_inj] at hv
  nlinarith [hp.out.two_le]

end Determinant

end Proofs.RankOneTorsion.RT_A1