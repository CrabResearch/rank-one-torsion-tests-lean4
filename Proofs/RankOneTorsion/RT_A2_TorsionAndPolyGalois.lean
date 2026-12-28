import Mathlib

/-! Arithmetic in the rank-one torsion test, and certificates for the centre at 11. -/

noncomputable section

namespace Proofs.RankOneTorsion.RT_A2

open Polynomial Finset
open scoped BigOperators

set_option maxHeartbeats 1200000

/-- The same monic polynomial over the integers and over each residue field. -/
def g (R : Type*) [CommRing R] : R[X] :=
  X^8 - 66*X^7 + 1786*X^6 - 25476*X^5 + 204517*X^4 -
    907940*X^3 + 2000194*X^2 - 1572901*X + 3

theorem g_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (g R).map φ = g S := by simp [g]

theorem g_degree (R : Type*) [CommRing R] [Nontrivial R] : (g R).natDegree = 8 := by
  unfold g
  compute_degree!

theorem g_monic (R : Type*) [CommRing R] : (g R).Monic := by
  unfold g
  monicity!

def node : Fin 9 → ℝ := ![0, 3/2, 9/2, 13/2, 8, 11, 27/2, 15, 66]

theorem sign_alternation (i : Fin 8) :
    (g ℝ).eval (node i.castSucc) * (g ℝ).eval (node i.succ) < 0 := by
  fin_cases i <;> norm_num [node, g, Fin.succ, Fin.castSucc, Matrix.cons_val]

theorem eight_positive_roots :
    ∃ x : Fin 8 → ℝ, StrictMono x ∧ ∀ i, 0 < x i ∧ (g ℝ).IsRoot (x i) := by
  have hn : StrictMono node := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> norm_num [node, Fin.succ, Fin.castSucc, Matrix.cons_val]
  have h (i : Fin 8) : ∃ t ∈ Set.Ioo (node i.castSucc) (node i.succ), (g ℝ).eval t = 0 := by
    have hl := hn (Fin.castSucc_lt_succ (i := i))
    have hc := (g ℝ).continuous.continuousOn (s := Set.Icc (node i.castSucc) (node i.succ))
    rcases mul_neg_iff.mp (sign_alternation i) with h | h
    · exact intermediate_value_Ioo' hl.le hc ⟨h.2, h.1⟩
    · exact intermediate_value_Ioo hl.le hc ⟨h.1, h.2⟩
  choose x hx hx' using h
  refine ⟨x, fun i j hij ↦ (hx i).2.trans_le ((hn.monotone ?_).trans (hx j).1.le),
    fun i ↦ ⟨lt_of_le_of_lt (show node 0 ≤ node i.castSucc from hn.monotone (Fin.zero_le _))
      (hx i).1, hx' i⟩⟩
  exact hij

section Cycles
open Equiv Equiv.Perm

theorem cube_isSwap {c : Perm (Fin 8)} (h : c.cycleType = {2, 3, 3}) :
    (c ^ 3).IsSwap := by
  obtain ⟨a, b, rfl, hd, ha, h2⟩ := mem_cycleType_iff.mp
    (show 2 ∈ c.cycleType by simp [h])
  rw [hd.cycleType_mul, ha.cycleType, h2] at h
  have hb : b.cycleType = {3, 3} := by
    simpa only [Multiset.singleton_add, Multiset.insert_eq_cons, Multiset.cons_inj_right] using h
  have hb3 : b ^ 3 = 1 := pow_prime_eq_one_iff.mpr (by simp [hb])
  have ha2 : a ^ 2 = 1 := pow_prime_eq_one_iff.mpr (by simp [ha.cycleType, h2])
  rw [hd.commute.mul_pow, hb3, mul_one, pow_succ, ha2, one_mul, isSwap_iff_cycleType,
    ha.cycleType, h2]

theorem symmetric_of_cycles (G : Subgroup (Perm (Fin 8))) {a b c : Perm (Fin 8)}
    (ma : a ∈ G) (mb : b ∈ G) (mc : c ∈ G)
    (ha : a.cycleType = {8}) (hb : b.cycleType = {7}) (hc : c.cycleType = {2, 3, 3}) :
    G = ⊤ := by
  have ca := card_cycleType_eq_one.mp (show a.cycleType.card = 1 by simp [ha])
  have cb := card_cycleType_eq_one.mp (show b.cycleType.card = 1 by simp [hb])
  rw [ca.cycleType, Multiset.singleton_inj] at ha
  rw [cb.cycleType, Multiset.singleton_inj] at hb
  have ha' (x : Fin 8) : a x ≠ x := by
    rw [← mem_support, Finset.eq_univ_of_card a.support (by simpa using ha)]
    simp
  obtain ⟨o, ho⟩ := Finset.card_eq_one.mp
    (show b.supportᶜ.card = 1 by simp [Finset.card_compl, hb])
  have bo (x : Fin 8) : b x = x ↔ x = o := by
    rw [← notMem_support, ← Finset.mem_compl, ho, Finset.mem_singleton]
  have pair (x y : Fin 8) (hne : x ≠ y) :
      ∃ f ∈ G, f x = o ∧ f y = a o := by
    obtain ⟨k, hk⟩ := ca.exists_pow_eq (ha' x) (ha' o)
    have hy : (a ^ k) y ≠ o := by rw [← hk]; exact (a ^ k).injective.ne hne.symm
    obtain ⟨n, hn⟩ := cb.exists_pow_eq (mt (bo _).mp hy) (mt (bo _).mp (ha' o))
    refine ⟨b ^ n * a ^ k, G.mul_mem (G.pow_mem mb _) (G.pow_mem ma _), ?_, hn⟩
    rw [mul_apply, hk]
    exact pow_apply_eq_self_of_apply_eq_self ((bo o).mpr rfl) _
  obtain ⟨x, y, hxy, he⟩ := cube_isSwap hc
  obtain ⟨f, mf, fx, fy⟩ := pair x y hxy
  have hs := G.mul_mem (G.mul_mem mf (G.pow_mem mc 3)) (G.inv_mem mf)
  rw [he, mul_swap_eq_swap_mul, mul_inv_cancel_right, fx, fy] at hs
  rw [eq_top_iff, ← closure_isSwap, Subgroup.closure_le]
  rintro _ ⟨i, j, hij, rfl⟩
  obtain ⟨k, mk, ki, kj⟩ := pair i j hij
  have ht := G.mul_mem (G.mul_mem (G.inv_mem mk) hs) mk
  rw [← kj, ← ki, mul_swap_eq_swap_mul, inv_mul_cancel_right] at ht
  simpa using ht

end Cycles

section Eleven

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The principal congruence condition, also for elements not yet known to be units. -/
def Principal (u : ℕ) (y : ℤ_[11]) : Prop := PadicInt.toZModPow u y = 1

theorem principal_iff (u : ℕ) (y : ℤ_[11]) :
    Principal u y ↔ (11 : ℤ_[11]) ^ u ∣ y - 1 := by
  have h := PadicInt.ker_toZModPow (p := 11) u
  norm_num at h
  rw [Principal, ← Ideal.mem_span_singleton, ← h, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]

theorem principal_small {u : ℕ} (hu : 1 ≤ u) {y : ℤ_[11]} (hy : Principal u y) :
    ‖y - 1‖ < 1 := by
  rw [PadicInt.norm_lt_one_iff_dvd]
  exact dvd_trans (dvd_pow_self _ (by omega : u ≠ 0)) ((principal_iff u y).mp hy)

private theorem unit_of_small {y : ℤ_[11]} (hy : ‖y - 1‖ < 1) :
    IsUnit y := by
  apply IsLocalRing.isUnit_of_mem_nonunits_one_sub_self
  rw [mem_nonunits_iff, PadicInt.not_isUnit_iff, norm_sub_rev]
  exact hy

/-- Hensel gives a root near one. The geometric sum is a unit, so the depth is retained. -/
theorem hensel_eighth {u : ℕ} (hu : 1 ≤ u) (y : ℤ_[11]) (hy : Principal u y) :
    ∃! z : ℤ_[11], Principal u z ∧ z ^ 8 = y := by
  let F : ℤ_[11][X] := X^8 - C y
  have hf (x : ℤ_[11]) : aeval x F = x ^ 8 - y := by simp [F]
  have hd : ‖aeval (1 : ℤ_[11]) F.derivative‖ = 1 := by
    have h8 : ‖((8 : ℕ) : ℤ_[11])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
    norm_num [F, derivative_X_pow] at h8 ⊢
    exact h8
  have hh : ‖aeval (1 : ℤ_[11]) F‖ < ‖aeval (1 : ℤ_[11]) F.derivative‖ ^ 2 := by
    rw [hf, one_pow, hd, one_pow, norm_sub_rev]
    exact principal_small hu hy
  obtain ⟨z, hz, hnear, _, huniq⟩ := hensels_lemma hh
  rw [hf, sub_eq_zero] at hz
  rw [hd] at hnear
  refine ⟨z, ⟨?_, hz⟩, fun w hw ↦ huniq w (by rw [hf, hw.2, sub_self])
    (by rw [hd]; exact principal_small hu hw.1)⟩
  have hred : PadicInt.toZMod z = 1 := by
    rw [← sub_eq_zero, ← map_one PadicInt.toZMod, ← map_sub, ← RingHom.mem_ker,
      PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact PadicInt.not_isUnit_iff.mpr hnear
  have hs : IsUnit (∑ i ∈ range 8, z ^ i) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
    simp only [map_sum, map_pow, hred, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    decide
  rw [principal_iff]
  have hy' := (principal_iff u y).mp hy
  rw [← hz, ← geom_sum_mul] at hy'
  exact (hs.dvd_mul_left).mp hy'

/-- All eight factors lie in the same principal congruence group. -/
theorem torus_parameters {u : ℕ} (hu : 1 ≤ u) (a b : Fin 4 → ℤ_[11]ˣ)
    (ha : ∀ i, Principal u (a i)) (hb : ∀ i, Principal u (b i)) :
    ∃ l : ℤ_[11]ˣ, Principal u l ∧ l ^ 8 = (∏ i, a i) / (∏ i, b i) ∧
      (let t := fun i ↦ l / a i
       let w := fun j ↦ l * b j
       (∀ i, Principal u (t i) ∧ Principal u (w i)) ∧
       (∏ i, t i * w i) = 1 ∧ ∀ i j, (t i)⁻¹ * w j = a i * b j) := by
  let ρ := Units.map (PadicInt.toZModPow (p := 11) u).toMonoidHom
  have hr (x : ℤ_[11]ˣ) : Principal u x ↔ ρ x = 1 := by
    rw [← Units.val_inj]
    rfl
  simp only [hr] at ha hb
  have h : Principal u (((∏ i, a i) / (∏ i, b i) : ℤ_[11]ˣ) : ℤ_[11]) := by
    rw [hr]
    simp [_root_.map_div, ha, hb]
  obtain ⟨z, ⟨hz, hz8⟩, _⟩ := hensel_eighth hu _ h
  let l := (unit_of_small (principal_small hu hz)).unit
  have hl : Principal u l := hz
  have h8 : l ^ 8 = (∏ i, a i) / (∏ i, b i) := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz8)
  refine ⟨l, hl, h8, ?_, ?_, ?_⟩
  · intro i
    rw [hr, hr, _root_.map_div, map_mul, ha, hb, (hr l).mp hl]
    simp
  · simp only [prod_mul_distrib, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
    rw [div_mul_eq_mul_div, ← mul_assoc (l ^ 4), ← pow_add]
    rw [show 4 + 4 = (8 : ℕ) from rfl, h8]
    simp
  · intro i j
    rw [inv_div, ← mul_assoc, div_mul_cancel]

end Eleven

section Residues

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance : Fact (Nat.Prime 53) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- A reducible monic polynomial has an irreducible divisor of degree at most half.
Test the root in its own residue field, without building a splitting field. -/
private theorem irreducible_by_frobenius {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X])
    (hm : f.Monic) (hd : 0 < f.natDegree)
    (test : ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (x : K), (p : K) = 0 →
      aeval x f = 0 → ∀ n : ℕ, 1 ≤ n → n ≤ f.natDegree / 2 → x ^ (p ^ n) ≠ x) :
    Irreducible f := by
  rw [hm.irreducible_iff_natDegree']
  refine ⟨fun he ↦ by simp [he] at hd, ?_⟩
  intro a b _ hb he h
  rw [Finset.mem_Ioc] at h
  obtain ⟨q, hq, hqb⟩ := exists_irreducible_of_natDegree_pos h.1
  let : Fact (Irreducible q) := ⟨hq⟩
  have hf : q ∣ f := he ▸ dvd_mul_of_dvd_right hqb a
  have hv : aeval (AdjoinRoot.root q) f = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hf
  have hp : (p : AdjoinRoot q) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (algebraMap (ZMod p) (AdjoinRoot q)) (ZMod.natCast_self p)
  apply test _ (AdjoinRoot.root q) hp hv q.natDegree (Irreducible.natDegree_pos hq)
    ((natDegree_le_of_dvd hqb hb.ne_zero).trans h.2)
  have hx := (hq.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).mp (dvd_refl q.natDegree)
  rw [Nat.card_eq_fintype_card, ZMod.card, ← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq] at hx
  simpa [sub_eq_zero] using hx

-- Repeated squaring modulo the proposed factor. The last equations are Bézout
-- certificates against each possible small residue degree.
set_option maxHeartbeats 8000000

private theorem frob5 {K : Type*} [Field K] (x : K) (hp : (5 : K) = 0)
    (hf : x^8 - 66*x^7 + 1786*x^6 - 25476*x^5 + 204517*x^4 - 907940*x^3 + 2000194*x^2 - 1572901*x + 3 = 0) (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 4) :
    x ^ (5 ^ n) ≠ x := by
  have e12 : x^12 = 2*x^7 + 2*x^6 + x^5 + 2*x^3 - x^2 - x - 2 := by
    calc x^12 = (x^6)^2 := by ring
         _ = _ := by
           linear_combination (x^4 + x^3 - 1) * hf + (13*x^11 - 344*x^10 + 4738*x^9 - 35808*x^8 + 140671*x^7 - 218094*x^6 - 90554*x^5 + 355483*x^4 - 181589*x^3 + 400039*x^2 - 314580*x + 1) * hp
  have e25 : x^25 = -x^7 - x^6 - x^4 + 2*x^2 + 1 := by
    calc x^25 = (x^12)^2 * x := by ring
         _ = _ := by
           rw [e12]
           linear_combination (-x^7 + 2*x^6 + x^5 + 2*x^4 - x^3 - 2*x^2 - x - 2) * hf + (x^15 - 12*x^14 + 385*x^13 - 5796*x^12 + 50765*x^11 - 259026*x^10 + 732832*x^9 - 1019273*x^8 + 623341*x^7 - 589662*x^6 + 696735*x^5 + 385714*x^4 - 592296*x^3 + 485499*x^2 - 629159*x + 1) * hp
  have e15 : x^15 = x^7 - x^6 - x^5 - x^3 + x^2 + x + 1 := by
    calc x^15 = (x^7)^2 * x := by ring
         _ = _ := by
           linear_combination (x^7 + x^6 - x^3 + 2*x^2 - x - 2) * hf + (13*x^14 - 344*x^13 + 4738*x^12 - 35808*x^11 + 140671*x^10 - 218067*x^9 - 91281*x^8 + 366004*x^7 - 267776*x^6 + 793928*x^5 - 1214439*x^4 + 666024*x^3 + 485496*x^2 - 629160*x + 1) * hp
  have e31 : x^31 = x^7 - x^6 + x^5 + 2*x^4 + 2*x^3 - x^2 + x + 2 := by
    calc x^31 = (x^15)^2 * x := by ring
         _ = _ := by
           rw [e15]
           linear_combination (x^7 - x^6 + 2*x^5 + x^4 + 2*x^2 + 2*x + 1) * hf + (13*x^14 - 371*x^13 + 5479*x^12 - 46700*x^11 + 232325*x^10 - 658312*x^9 + 1036203*x^8 - 923582*x^7 + 157148*x^6 + 601043*x^5 - 477806*x^4 + 10671*x^3 + 229121*x^2 + 314579*x - 1) * hp
  have e62 : x^62 = -x^7 + 2*x^6 - x^5 - 2*x^4 + x^3 + x^2 + 2*x - 2 := by
    calc x^62 = (x^31)^2 := by ring
         _ = _ := by
           rw [e31]
           linear_combination (x^6 - x^5 + x^4 + 2*x^2 - 2*x + 2) * hf + (13*x^13 - 370*x^12 + 5466*x^11 - 46356*x^10 + 227613*x^9 - 623269*x^8 + 907140*x^7 - 807332*x^6 + 769755*x^5 - 1245058*x^4 + 1792415*x^3 - 1429240*x^2 + 629162*x) * hp
  have e125 : x^125 = -2*x^7 - x^5 + x^4 + x^3 - 2*x^2 + 2*x - 1 := by
    calc x^125 = (x^62)^2 * x := by ring
         _ = _ := by
           rw [e62]
           linear_combination (x^7 + 2*x^6 + 2*x^5 + x^4 - 2*x^2 - 2*x + 2) * hf + (12*x^14 - 330*x^13 + 4407*x^12 - 31416*x^11 + 109616*x^10 - 113600*x^9 - 162536*x^8 + 1218*x^7 + 300022*x^6 + 43403*x^5 + 355094*x^4 + 534093*x^3 - 1429238*x^2 + 629162*x - 1) * hp
  have e9 : x^9 = -x^5 - 2*x^4 + x^3 + 2*x^2 - 2*x + 2 := by
    calc x^9 = (x^4)^2 * x := by ring
         _ = _ := by
           linear_combination (x + 1) * hf + (13*x^8 - 344*x^7 + 4738*x^6 - 35808*x^5 + 140685*x^4 - 218451*x^3 - 85459*x^2 + 314580*x - 1) * hp
  have e19 : x^19 = -2*x^7 - x^4 + 2*x^2 - 2 := by
    calc x^19 = (x^9)^2 * x := by ring
         _ = _ := by
           rw [e9]
           linear_combination (x^3 + x - 1) * hf + (14*x^10 - 357*x^9 + 5107*x^8 - 41274*x^7 + 187042*x^6 - 446039*x^5 + 537071*x^4 - 581625*x^3 + 714617*x^2 - 314580*x + 1) * hp
  have e39 : x^39 = x^7 - x^6 + x^5 - x^4 + x^3 + x^2 - x - 1 := by
    calc x^39 = (x^19)^2 * x := by ring
         _ = _ := by
           rw [e19]
           linear_combination (-x^7 - x^6 - x^4 - x + 2) * hf + (x^15 - 13*x^14 + 344*x^13 - 4737*x^12 + 35795*x^11 - 140329*x^10 + 213356*x^9 + 126350*x^8 - 495785*x^7 + 394230*x^6 - 263485*x^5 - 263394*x^4 + 763213*x^3 - 1114658*x^2 + 629162*x - 1) * hp
  have e78 : x^78 = -x^7 - x^6 - x^4 + x^3 - 1 := by
    calc x^78 = (x^39)^2 := by ring
         _ = _ := by
           rw [e39]
           linear_combination (x^6 - x^5 + x^4 - x^3 + 2*x - 1) * hf + (13*x^13 - 370*x^12 + 5465*x^11 - 46368*x^10 + 227943*x^9 - 627599*x^8 + 936383*x^7 - 885660*x^6 + 627718*x^5 + 89499*x^4 - 981666*x^3 + 1029199*x^2 - 314581*x + 1) * hp
  have e156 : x^156 = 2*x^7 + x^6 + 2*x^5 - 2*x^3 + x^2 + 2*x - 2 := by
    calc x^156 = (x^78)^2 := by ring
         _ = _ := by
           rw [e78]
           linear_combination (x^6 - 2*x^5 - 2*x^4 - 2*x^3 + x^2 - 2*x + 1) * hf + (14*x^13 - 383*x^12 + 5784*x^11 - 50406*x^10 + 253932*x^9 - 691982*x^8 + 839111*x^7 - 243710*x^6 + 439408*x^5 - 1433277*x^4 + 1296247*x^3 - 1029200*x^2 + 314581*x) * hp
  have e312 : x^312 = -x^7 - 2*x^6 + 2*x^5 - x^4 - x^3 - x^2 - x - 2 := by
    calc x^312 = (x^156)^2 := by ring
         _ = _ := by
           rw [e156]
           linear_combination (-x^6 - 2*x^5 - 2*x^4 - 2*x^3 + x^2 + 2) * hf + (x^14 - 12*x^13 + 333*x^12 - 4406*x^11 + 31400*x^10 - 109244*x^9 + 108122*x^8 + 209250*x^7 - 233874*x^6 + 362694*x^5 - 1111006*x^4 + 677760*x^3 - 800078*x^2 + 629159*x) * hp
  have e625 : x^625 = -x^7 + 2*x^6 + 2*x^5 - x^4 - 2*x^3 + 2*x - 2 := by
    calc x^625 = (x^312)^2 * x := by ring
         _ = _ := by
           rw [e312]
           linear_combination (x^7 - x^5 - x^4 - 2*x^3 + 2*x - 1) * hf + (14*x^14 - 357*x^13 + 5081*x^12 - 40557*x^11 + 176824*x^10 - 363516*x^9 + 163733*x^8 + 299531*x^7 - 267171*x^6 + 398597*x^5 - 225079*x^4 - 981663*x^3 + 1029200*x^2 - 314581*x + 1) * hp
  intro h
  interval_cases n
  · change x^5 = x at h
    apply one_ne_zero (α := K)
    linear_combination (x^4 - 2*x^3 + x + 2) * hf + (-x^7 - 2*x^6 + 2*x^5 + 2*x^4 - x^3 - 2*x^2 + 2*x + 1) * h + (14*x^11 - 384*x^10 + 5809*x^9 - 51081*x^8 + 263064*x^7 - 758834*x^6 + 1083945*x^5 - 529380*x^4 - 36862*x^3 - 485497*x^2 + 629160*x - 1) * hp
  · change x^25 = x at h
    rw [e25] at h
    apply one_ne_zero (α := K)
    linear_combination (2*x^5 + x^4 + 2*x^3 - 2*x^2 - x - 2) * hf + (2*x^6 + 2*x^5 + x^4 + 2*x^3 + 2*x^2 - 2*x + 2) * h + (27*x^12 - 701*x^11 + 9861*x^10 - 77451*x^9 + 333164*x^8 - 710156*x^7 + 669724*x^6 - 817963*x^5 + 1329456*x^4 - 592298*x^3 + 485497*x^2 - 629159*x + 1) * hp
  · change x^125 = x at h
    rw [e125] at h
    apply one_ne_zero (α := K)
    linear_combination (x^6 + x^5 + 2*x^4 + 2*x^2 - x - 2) * hf + (-2*x^7 + 2*x^5 - 2*x^4 - 2*x^3 + 2*x - 2) * h + (-x^14 + 13*x^13 - 344*x^12 + 4764*x^11 - 36523*x^10 + 150900*x^9 - 300984*x^8 + 288239*x^7 - 571686*x^6 + 1023048*x^5 - 899860*x^4 + 666024*x^3 + 485495*x^2 - 629159*x + 1) * hp
  · change x^625 = x at h
    rw [e625] at h
    apply one_ne_zero (α := K)
    linear_combination (x^6 + 2*x^4 + 2*x^3 + x^2 + x - 2) * hf + (x^7 + x^6 + 2*x^5 - x^4 + 2*x^3 - 2*x^2 + 2*x - 1) * h + (13*x^13 - 358*x^12 + 5120*x^11 - 41591*x^10 + 191077*x^9 - 471998*x^8 + 600661*x^7 - 471996*x^6 - 40422*x^5 + 492515*x^4 - 448635*x^3 + 1114656*x^2 - 629160*x + 1) * hp

private theorem frob19 {K : Type*} [Field K] (x : K) (hp : (19 : K) = 0)
    (hf : x^7 - x^6 - 8*x^5 - 4*x^4 + 7*x^3 - 7*x^2 + 8*x + 2 = 0) (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 3) :
    x ^ (19 ^ n) ≠ x := by
  have e9 : x^9 = 2*x^6 - 7*x^5 - 2*x^4 - 7*x^3 - 4*x^2 + 2*x + 1 := by
    calc x^9 = (x^4)^2 * x := by ring
         _ = _ := by
           linear_combination (x^2 + x + 9) * hf + (x^6 + 4*x^5 + 2*x^4 - 3*x^3 + 3*x^2 - 4*x - 1) * hp
  have e19 : x^19 = x^6 + 7*x^5 + 4*x^4 - 7*x^3 + 6*x^2 + 4*x + 5 := by
    calc x^19 = (x^9)^2 * x := by ring
         _ = _ := by
           rw [e9]
           linear_combination (4*x^6 - 5*x^5 - 8*x^4 + 6*x^3 - x^2 - x + 7) * hf + (-x^12 + 4*x^11 - 2*x^10 - x^9 + 9*x^8 + 2*x^7 - 2*x^6 + 8*x^5 - 2*x^4 - 3*x^3 + 3*x^2 - 3*x - 1) * hp
  have e11 : x^11 = 9*x^6 - x^5 - 6*x^3 + 7*x^2 - 2*x - 9 := by
    calc x^11 = (x^5)^2 * x := by ring
         _ = _ := by
           linear_combination (x^4 + x^3 + 9*x^2 + 2*x - 5) * hf + (x^8 + 4*x^7 + 2*x^6 - 5*x^5 + x^4 - x^3 - 4*x^2 + 2*x + 1) * hp
  have e22 : x^22 = 5*x^6 + x^5 - 3*x^4 + 8*x^3 - 2*x^2 - 5*x - 2 := by
    calc x^22 = (x^11)^2 := by ring
         _ = _ := by
           rw [e11]
           linear_combination (5*x^5 + 6*x^4 + 9*x^3 + 7*x^2 - 3*x - 6) * hf + (4*x^12 - x^11 + 2*x^10 - 2*x^9 + 11*x^8 + 2*x^7 - 10*x^6 - 9*x^5 + 2*x^4 + x^3 - 8*x^2 + 5*x + 5) * hp
  have e45 : x^45 = -8*x^6 + 7*x^5 - 5*x^4 + 2*x^3 + 3*x^2 + 3*x - 4 := by
    calc x^45 = (x^22)^2 * x := by ring
         _ = _ := by
           rw [e22]
           linear_combination (6*x^6 - 3*x^5 - 3*x^4 - 5*x^3 - 2*x^2 + 2*x + 2) * hf + (x^13 + x^12 + x^11 + 4*x^10 - 4*x^9 - 5*x^8 - 2*x^7 + 2*x^6 - 2*x^5 + x^4 + 3*x^3 + x^2 - x) * hp
  have e90 : x^90 = 8*x^6 + 7*x^5 - 9*x^4 - 4*x^3 - 6*x^2 + 8*x - 1 := by
    calc x^90 = (x^45)^2 := by ring
         _ = _ := by
           rw [e45]
           linear_combination (7*x^5 + 9*x^4 + 4*x^3 + 2*x^2 + 7*x - 1) * hf + (3*x^12 - 6*x^11 + 10*x^10 + x^8 + 6*x^6 - 7*x^5 - x^4 + 2*x^3 - 4*x^2 - 2*x + 1) * hp
  have e180 : x^180 = x^6 - 3*x^5 + 3*x^4 - 7*x^3 + 4*x^2 + x - 7 := by
    calc x^180 = (x^90)^2 := by ring
         _ = _ := by
           rw [e90]
           linear_combination (7*x^5 + 5*x^4 + 4*x^3 - 4*x^2 + 4*x + 4) * hf + (3*x^12 + 6*x^11 - 2*x^10 - 6*x^9 - 4*x^8 + 6*x^7 + 10*x^6 - 3*x^5 - 5*x^4 - 3*x^3 + 4*x^2 - 3*x) * hp
  have e361 : x^361 = 9*x^6 - 2*x^5 + 4*x^4 + 7*x^3 - 5*x^2 + 2*x - 5 := by
    calc x^361 = (x^180)^2 * x := by ring
         _ = _ := by
           rw [e180]
           linear_combination (x^6 - 5*x^5 - x^4 + 7*x^3 - 7*x^2 + 4*x - 7) * hf + (x^11 - 4*x^10 + 2*x^9 + x^8 - 2*x^6 + 2*x^5 - 3*x^4 + 3*x^3 - 4*x^2 + 5*x + 1) * hp
  have e13 : x^13 = 4*x^6 - x^5 - 5*x^4 + 5*x^3 - 6*x^2 - 6*x + 3 := by
    calc x^13 = (x^6)^2 * x := by ring
         _ = _ := by
           linear_combination (x^6 + x^5 + 9*x^4 + 2*x^3 - 5*x^2 + 9*x + 8) * hf + (x^10 + 4*x^9 + 2*x^8 - 5*x^7 + 5*x^6 + 4*x^5 - 5*x^4 + 2*x^3 - 4*x - 1) * hp
  have e26 : x^26 = -6*x^6 - 9*x^5 + 4*x^4 - x^3 + 2*x^2 + 7*x + 9 := by
    calc x^26 = (x^13)^2 := by ring
         _ = _ := by
           rw [e13]
           linear_combination (-3*x^5 + 8*x^4 + 2*x^3 + 9*x^2 + 7*x) * hf + (x^12 - x^11 - 3*x^10 + 5*x^9 + 2*x^8 - 4*x^7 + 15*x^6 - 4*x^5 - 4*x^4 + 4*x^3 - 4*x^2 - 3*x) * hp
  have e53 : x^53 = -6*x^6 - 4*x^5 - 2*x^4 + 6*x^3 + 6*x^2 + 3*x + 4 := by
    calc x^53 = (x^26)^2 * x := by ring
         _ = _ := by
           rw [e26]
           linear_combination (-2*x^6 - 8*x^5 + 9*x^4 - 9*x^3 - 2*x^2 + 9*x - 2) * hf + (2*x^13 + 6*x^12 - 6*x^10 + 3*x^9 - 7*x^8 - 19*x^7 + 8*x^6 - x^5 - x^4 + 10*x^3 + 2*x^2 + 4*x) * hp
  have e107 : x^107 = 8*x^6 - 3*x^5 + 8*x^4 + 5*x^3 - 8*x^2 - 5*x - 7 := by
    calc x^107 = (x^53)^2 * x := by ring
         _ = _ := by
           rw [e53]
           linear_combination (-2*x^6 + 8*x^5 - 6*x^4 - 6*x^3 + 9*x^2 + 6*x - 6) * hf + (2*x^13 + 2*x^12 + 2*x^11 - 7*x^9 - 13*x^8 + 6*x^7 + 2*x^6 - 2*x^5 + 7*x^4 + 4*x^3 - 4*x^2 + 3*x + 1) * hp
  have e214 : x^214 = -4*x^6 - 3*x^5 - 6*x^4 - 4*x^3 + 5*x^2 + 7*x + 7 := by
    calc x^214 = (x^107)^2 := by ring
         _ = _ := by
           rw [e107]
           linear_combination (7*x^5 - 3*x^4 - 2*x^2 - 5*x + 2) * hf + (3*x^12 - 2*x^11 + 10*x^10 + 2*x^9 - 8*x^8 + 5*x^7 - 16*x^6 - 5*x^5 - 3*x^4 - x^3 + 10*x^2 + 3*x + 2) * hp
  have e428 : x^428 = 5*x^6 + 4*x^5 - 2*x^4 - x^3 + 2*x^2 + x - 9 := by
    calc x^428 = (x^214)^2 := by ring
         _ = _ := by
           rw [e214]
           linear_combination (-3*x^5 + 2*x^4 - 3*x^3 - 7*x^2 - x - 9) * hf + (x^12 + x^11 + 2*x^10 + 4*x^9 + x^8 - 7*x^7 - 7*x^6 - 12*x^5 - 9*x^4 + 7*x^3 + 4*x^2 + 9*x + 4) * hp
  have e857 : x^857 = x^6 - 2*x^5 + 4*x^4 - 7*x^3 + 9*x^2 + 3*x + 9 := by
    calc x^857 = (x^428)^2 * x := by ring
         _ = _ := by
           rw [e428]
           linear_combination (6*x^6 + 8*x^5 - 5*x^4 + 4*x^2 + 5) * hf + (x^13 + 2*x^12 + 3*x^11 + 3*x^10 - 2*x^9 - x^7 - 9*x^6 + 4*x^5 + 4*x^4 - 5*x^3 + 2*x - 1) * hp
  have e1714 : x^1714 = -5*x^6 - 8*x^5 + 6*x^4 - 2*x^3 + 4*x^2 - x - 7 := by
    calc x^1714 = (x^857)^2 := by ring
         _ = _ := by
           rw [e857]
           linear_combination (x^5 - 3*x^4 - 2*x^3 + 5*x^2 - 6*x + 6) * hf + (x^10 - 3*x^9 + 2*x^8 - 2*x^7 + 5*x^6 - 7*x^5 + 12*x^4 - 10*x^3 + 13*x^2 + x + 4) * hp
  have e3429 : x^3429 = -9*x^6 - 4*x^5 + 4*x^4 + 9*x^3 + 4*x^2 + 2*x + 8 := by
    calc x^3429 = (x^1714)^2 * x := by ring
         _ = _ := by
           rw [e1714]
           linear_combination (6*x^6 - 9*x^5 + 5*x^4 - 5*x^3 + 4*x^2 - 8*x - 4) * hf + (x^13 + 5*x^12 + 2*x^11 - 6*x^10 - x^9 + x^8 + 9*x^6 - 11*x^5 + 6*x^4 - 6*x^3 + 2*x^2 + 5*x) * hp
  have e6859 : x^6859 = 2*x^6 - 8*x^5 - 9*x^4 - 7*x^3 - 6*x^2 + 2*x - 5 := by
    calc x^6859 = (x^3429)^2 * x := by ring
         _ = _ := by
           rw [e3429]
           linear_combination (5*x^6 + x^5 + 4*x^4 + 9*x^3 - 4*x^2 + 2*x - 7) * hf + (4*x^13 + 4*x^12 - x^11 - 9*x^10 - 6*x^9 + 6*x^8 - 5*x^7 - 2*x^6 + 7*x^5 + x^4 + 8*x^3 - x^2 + 6*x + 1) * hp
  intro h
  interval_cases n
  · change x^19 = x at h
    rw [e19] at h
    apply one_ne_zero (α := K)
    linear_combination (8*x^5 + 8*x^4 - 2*x^3 + 6*x^2 - x + 9) * hf + (-8*x^6 - x^5 - x^4 + 5*x^3 - 4*x^2 + 4*x + 8) * h + (3*x^11 + 6*x^10 + 2*x^9 - x^8 + 3*x^7 + 5*x^6 - 10*x^5 + 5*x^4 - 5*x^3 + x^2 - 6*x - 3) * hp
  · change x^361 = x at h
    rw [e361] at h
    apply one_ne_zero (α := K)
    linear_combination (-7*x^5 + 9*x^4 + 4*x^3 - 2*x^2 + 9*x + 1) * hf + (5*x^6 - 7*x^5 - x^4 - 6*x^3 - 2*x^2 + 6*x + 4) * h + (-2*x^12 + 3*x^11 - 4*x^10 + 5*x^9 + 10*x^8 - 9*x^7 + 11*x^6 - 2*x^5 - 10*x^4 + 2*x^3 - 3*x^2 + 1) * hp
  · change x^6859 = x at h
    rw [e6859] at h
    apply one_ne_zero (α := K)
    linear_combination (x^5 - 7*x^4 - x^3 + x^2 - 6*x - 9) * hf + (9*x^6 + 2*x^5 + 2*x^4 - 7*x^3 - 3*x^2 + 6*x) * h + (-x^12 + 4*x^11 + 5*x^10 + 3*x^9 - x^7 - 4*x^6 - 3*x^5 + 4*x^4 + x^3 - 2*x^2 + 6*x + 1) * hp

theorem sep5 : (g (ZMod 5)).Separable := by
  have hp : (5 : (ZMod 5)[X]) = 0 := by simpa using CharP.cast_eq_zero ((ZMod 5)[X]) 5
  refine ⟨2*X^5 - X^4 - 2*X^3 - 2*X^2 - 1, X^6 + X^4 + 2*X^2 - X + 1, ?_⟩
  simp [g, Polynomial.C_ofNat]
  linear_combination (2*X^13 - 119*X^12 + 2872*X^11 - 36090*X^10 + 251974*X^9 - 965030*X^8 + 1878134*X^7 - 1660719*X^6 + 1037699*X^5 - 1805019*X^4 + 3119280*X^3 - 2374042*X^2 + 1429238*X - 314581) * hp

theorem sep19 : (g (ZMod 19)).Separable := by
  have hp : (19 : (ZMod 19)[X]) = 0 := by simpa using CharP.cast_eq_zero ((ZMod 19)[X]) 19
  refine ⟨-4*X^6 + 7*X^5 - X^4 - 6*X^3 + 9*X^2 + 6*X + 4, -9*X^7 - 5*X^6 + 9*X^5 + X^4 + 7*X^3 + 5*X^2 + 5*X + 6, ?_⟩
  simp [g, Polynomial.C_ofNat]
  linear_combination (-4*X^14 + 231*X^13 - 5351*X^12 + 63324*X^11 - 401445*X^10 + 1282247*X^9 - 1550987*X^8 - 559343*X^7 + 2127191*X^6 - 2272591*X^5 + 2049808*X^4 - 289778*X^3 - 296952*X^2 + 518223*X - 496705) * hp

theorem sep53 : (g (ZMod 53)).Separable := by
  have hp : (53 : (ZMod 53)[X]) = 0 := by simpa using CharP.cast_eq_zero ((ZMod 53)[X]) 53
  refine ⟨X^6 + 13*X^5 - 12*X^4 - 4*X^3 - 9*X^2 + 21*X - 9, -20*X^7 + 11*X^6 - 24*X^5 - 23*X^4 - 14*X^3 + 26*X^2 - 7*X - 12, ?_⟩
  simp [g, Polynomial.C_ofNat]
  linear_combination (-3*X^14 + 175*X^13 - 4126*X^12 + 50470*X^11 - 342586*X^10 + 1289480*X^9 - 2622803*X^8 + 2997315*X^7 - 2051088*X^6 + 556164*X^5 - 2404972*X^4 + 3766269*X^3 - 1646132*X^2 - 430909*X + 356128) * hp

set_option maxHeartbeats 1200000

theorem irreducible5 : Irreducible (g (ZMod 5)) := by
  apply irreducible_by_frobenius _ (g_monic _) (by rw [g_degree]; decide)
  intro K _ _ x hp hf
  rw [g_degree]
  apply frob5 x (by simpa using hp)
  simpa [g, map_ofNat] using hf

def f19 : (ZMod 19)[X] := X^7 - X^6 - 8*X^5 - 4*X^4 + 7*X^3 - 7*X^2 + 8*X + 2

theorem factor19 :
    g (ZMod 19) = (X - 8) * f19 ∧
    Irreducible (X - 8 : (ZMod 19)[X]) ∧ Irreducible f19 ∧
    (X - 8 : (ZMod 19)[X]).natDegree = 1 ∧ f19.natDegree = 7 := by
  have hd : f19.natDegree = 7 := by unfold f19; compute_degree!
  refine ⟨?_, ?_, ?_, by compute_degree!, hd⟩
  · have hp : (19 : (ZMod 19)[X]) = 0 := by simpa using CharP.cast_eq_zero ((ZMod 19)[X]) 19
    unfold g f19
    linear_combination (-3*X^7 + 94*X^6 - 1344*X^5 + 10762*X^4 - 47783*X^3 + 105270*X^2 - 82781*X + 1) * hp
  · simpa [Polynomial.C_ofNat] using irreducible_X_sub_C (8 : ZMod 19)
  · apply irreducible_by_frobenius _ (by unfold f19; monicity!) (by omega)
    intro K _ _ x hp hf
    rw [hd]
    apply frob19 x (by simpa using hp)
    simpa [f19, map_ofNat] using hf

def q53 : (ZMod 53)[X] := X^2 + 2*X - 18
def r53 : (ZMod 53)[X] := X^3 - 24*X^2 - 18*X - 15
def s53 : (ZMod 53)[X] := X^3 + 9*X^2 + X - 10

theorem factor53 :
    g (ZMod 53) = q53 * r53 * s53 ∧ Irreducible q53 ∧ Irreducible r53 ∧ Irreducible s53 ∧
    q53.natDegree = 2 ∧ r53.natDegree = 3 ∧ s53.natDegree = 3 := by
  have hq : q53.natDegree = 2 := by unfold q53; compute_degree!
  have hr : r53.natDegree = 3 := by unfold r53; compute_degree!
  have hs : s53.natDegree = 3 := by unfold s53; compute_degree!
  refine ⟨?_, ?_, ?_, ?_, hq, hr, hs⟩
  · have hp : (53 : (ZMod 53)[X]) = 0 := by simpa using CharP.cast_eq_zero ((ZMod 53)[X]) 53
    unfold g q53 r53 s53
    linear_combination (-X^7 + 39*X^6 - 473*X^5 + 3786*X^4 - 17209*X^3 + 37760*X^2 - 29627*X + 51) * hp
  all_goals
    apply irreducible_of_degree_le_three_of_not_isRoot (by simp [hq, hr, hs])
    simp only [IsRoot, q53, r53, s53, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
    decide

def roots11 : Fin 8 → ZMod 11 := ![1, 3, 4, 5, 6, 7, 8, 10]

theorem split11 :
    g (ZMod 11) = ∏ i, (X - C (roots11 i)) ∧ Function.Injective roots11 ∧
    (g (ZMod 11)).Separable ∧ (-7 : ZMod 11) = 2^2 := by
  have hinj : Function.Injective roots11 := by unfold Function.Injective; decide
  have he : g (ZMod 11) = ∏ i, (X - C (roots11 i)) := by
    have hp : (11 : (ZMod 11)[X]) = 0 := by simpa using CharP.cast_eq_zero ((ZMod 11)[X]) 11
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    change g (ZMod 11) = (X - C 1) * ((X - C 3) * ((X - C 4) * ((X - C 5) *
      ((X - C 6) * ((X - C 7) * ((X - C 8) * (X - C 10)))))))
    simp only [g, C_1, C_ofNat]
    linear_combination (-2*X^7 + 88*X^6 - 1556*X^5 + 13948*X^4 - 65304*X^3 + 144402*X^2 - 100511*X - 18327) * hp
  exact ⟨he, hinj, he.symm ▸ separable_prod_X_sub_C_iff.mpr hinj, by decide⟩

theorem squarefree_reductions :
    Squarefree (g (ZMod 5)) ∧ Squarefree (g (ZMod 19)) ∧
    Squarefree (g (ZMod 53)) ∧ Squarefree (g (ZMod 11)) :=
  ⟨sep5.squarefree, sep19.squarefree, sep53.squarefree, split11.2.2.1.squarefree⟩

end Residues

section RowOperations
open Matrix
variable {l : ℕ} [NeZero l]

/-- Exponent matrix. The distinguished coordinate is indexed by zero. -/
def L (l p u : ℕ) [NeZero l] : Matrix (Fin l) (Fin l) ℤ :=
  Matrix.of fun i j ↦ (if j = 0 then 1 else 0) +
    if i = j then (if i = 0 then 0 else (p : ℤ)^u) else 0

def subtractFirst (l : ℕ) [NeZero l] : Matrix (Fin l) (Fin l) ℤ :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) -
    if j = 0 then (if i = 0 then 0 else 1) else 0

theorem L_apply (p u : ℕ) (x : Fin l → ℤ) (i : Fin l) :
    (L l p u *ᵥ x) i = x 0 + if i = 0 then 0 else (p : ℤ)^u * x i := by
  simp [mulVec_apply_eq_sum, L, add_mul, sum_add_distrib, ite_mul]

theorem det_subtractFirst : (subtractFirst l).det = 1 := by
  rw [det_of_isLowerTriangular]
  · apply prod_eq_one
    intro i _
    by_cases h : i = 0 <;> simp [subtractFirst, h]
  · intro i j hij
    change i < j at hij
    simp [subtractFirst, hij.ne, (Fin.zero_le i |>.trans_lt hij).ne']

theorem diagonalize_L (p u : ℕ) :
    subtractFirst l * L l p u =
      diagonal (fun i ↦ if i = 0 then (1 : ℤ) else (p : ℤ)^u) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [subtractFirst, of_apply, sub_mul, sum_sub_distrib, ite_mul, zero_mul, one_mul,
    sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hij : i = j <;>
    simp_all [L]

theorem det_L (p u : ℕ) : (L l p u).det = (p : ℤ) ^ (u * (l - 1)) := by
  have h := congrArg Matrix.det (diagonalize_L (l := l) p u)
  rw [det_mul, det_subtractFirst, one_mul, det_diagonal] at h
  rw [h, ← mul_prod_erase _ _ (mem_univ (0 : Fin l)), ite_eq_left rfl, one_mul, pow_mul]
  rw [prod_congr rfl (g := fun _ ↦ (p : ℤ)^u) (fun i hi ↦ ite_eq_right (mem_erase.mp hi).1)]
  simp

end RowOperations

section FormalTorus

open MvPowerSeries
variable {ι k : Type*} [Finite ι] [DecidableEq ι] [Field k]

private theorem subst_ok {R τ σ : Type*} [CommRing R] [Finite σ]
    {z : σ → MvPowerSeries τ R} (hz : ∀ i, (z i).constantCoeff = 0) : HasSubst z :=
  ⟨fun i ↦ by rw [hz]; exact ⟨1, pow_one _⟩, fun _ ↦ Set.toFinite _⟩

omit [DecidableEq ι] in
private theorem order_subst_ge {z : ι → MvPowerSeries ι k}
    (hz : ∀ i, (z i).constantCoeff = 0) (f : MvPowerSeries ι k) :
    f.order ≤ (f.subst z).order := by
  have h : 1 ≤ ⨅ i, (z i).order :=
    le_iInf fun i ↦ one_le_order_iff_constCoeff_eq_zero.mpr (hz i)
  exact le_trans (by simpa using mul_le_mul_left h f.order) (le_order_subst (subst_ok hz) f)

/-- The anchor replaces one of the two indices by zero. -/
def axis {R : Type*} [CommRing R] (o : ι → ι) (q : ℕ) (i : ι) : MvPowerSeries ι R :=
  if o i = i then MvPowerSeries.X i else
    (1 + MvPowerSeries.X (o i)) * (1 + MvPowerSeries.X i)^q - 1

omit [Finite ι] in
theorem axis_zero {R : Type*} [CommRing R] (o : ι → ι) (q : ℕ) (i : ι) :
    (axis (R := R) o q i).constantCoeff = 0 := by
  unfold axis
  split <;> simp

/-- A second integral torus homomorphism completes the substitution to uniform
Frobenius. This also proves injectivity on monomials, without a cancellation
assumption on the leading homogeneous component. -/
theorem axis_order (p u : ℕ) [Fact p.Prime] [CharP k p] (o : ι → ι)
    (ho : ∀ i, o (o i) = o i) (f : MvPowerSeries ι k) :
    (f.subst (axis (R := k) o (p^u))).order ≤ (p^u : ℕ) • f.order := by
  let : CharP (MvPowerSeries ι k) p :=
    charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := ι) (R := k)) p
  have hq : p^u ≠ 0 := pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero
  let Y : ι → MvPowerSeries ι k := MvPowerSeries.X
  let z := fun i ↦ if o i = i then (Y i)^(p^u) else
    (1 + Y i) * (1 + Y (o i))⁻¹ - 1
  have z0 : ∀ i, (z i).constantCoeff = 0 := by
    intro i
    dsimp [z]
    split <;> simp [Y, (Fact.out : Nat.Prime p).ne_zero, MvPowerSeries.constantCoeff_inv]
  have hz := subst_ok z0
  have he : (fun i ↦ subst z (axis (R := k) o (p^u) i)) =
      fun i ↦ (Y i)^(p^u) := by
    funext i
    by_cases hi : o i = i
    · simp [axis, hi, subst_X hz, z, Y]
    · have hi' : (1 + Y (o i)) * (1 + Y (o i))⁻¹ = 1 :=
        MvPowerSeries.mul_inv_cancel _ (by simp [Y])
      have h1 : subst z (1 : MvPowerSeries ι k) = 1 := by
        rw [← substAlgHom_apply hz, map_one]
      have hadd (x : MvPowerSeries ι k) : 1 + (x - 1) = x := by abel
      simp only [axis, ite_eq_right hi, subst_sub hz, subst_mul hz, subst_add hz, subst_X hz,
        subst_pow hz, h1, z, ite_eq_left (ho i), hadd]
      have hpow (x : MvPowerSeries ι k) : (1 + x)^(p^u) = 1 + x^(p^u) := by
        rw [add_pow_char_pow, one_pow]
      rw [← hpow (Y (o i)), ← mul_pow, mul_left_comm, hi', mul_one, hpow]
      abel
  refine (order_subst_ge z0 _).trans ?_
  rw [subst_comp_subst_apply (subst_ok (axis_zero o _)) hz, he]
  simpa only [MvPowerSeries.expand, substAlgHom_apply, Y] using (order_expand (p^u) hq f).le

variable {r s : ℕ} [NeZero r] [NeZero s]

def tensor {R : Type*} [CommRing R] (p u : ℕ)
    (f : MvPowerSeries (Fin r × Fin s) R) :=
  (f.subst (axis (R := R) (fun i ↦ (0, i.2)) (p^u))).subst
    (axis (R := R) (fun i ↦ (i.1, 0)) (p^u))

theorem tensor_order (p u : ℕ) [Fact p.Prime] [CharP k p]
    (f : MvPowerSeries (Fin r × Fin s) k) :
    (tensor p u f).order ≤ (p^(2*u) : ℕ) • f.order := by
  unfold tensor
  let row : Fin r × Fin s → Fin r × Fin s := fun i ↦ (0, i.2)
  let col : Fin r × Fin s → Fin r × Fin s := fun i ↦ (i.1, 0)
  have h := axis_order p u col (fun _ ↦ rfl) (f.subst (axis (R := k) row (p^u)))
  rw [two_mul, pow_add, mul_smul]
  exact h.trans (nsmul_le_nsmul_right (axis_order p u row (fun _ ↦ rfl) f) _)

end FormalTorus

section Valuation

open Filter Topology IsUltrametricDist
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- A real-valued additive valuation, in the normalization where the norm is
`exp (-v)`. Statements using it below include the nonzero assertion separately. -/
def v (x : K) : ℝ := -Real.log ‖x‖

omit [CompleteSpace K] in
private theorem norm_sum_unique (f : ℕ → K) (hs : Summable f) (j : ℕ)
    (hj : 0 < ‖f j‖) (h : ∀ i, i ≠ j → ‖f i‖ < ‖f j‖) :
    ‖∑' i, f i‖ = ‖f j‖ := by
  apply tendsto_nhds_unique_of_eventuallyEq hs.hasSum.norm tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop ({j} : Finset ℕ)] with s hs'
  have hj' : j ∈ s := hs' (mem_singleton_self j)
  have hl : ‖∑ i ∈ s.erase j, f i‖ < ‖f j‖ := by
    rcases (s.erase j).eq_empty_or_nonempty with e | he
    · simpa [e] using hj
    obtain ⟨i, hi, hi'⟩ := exists_norm_finsetSum_le_of_nonempty he f
    exact hi'.trans_lt (h i (mem_erase.mp hi).1)
  change ‖∑ i ∈ s, f i‖ = ‖f j‖
  rw [← add_sum_erase _ _ hj', norm_add_eq_max_of_norm_ne_norm hl.ne', max_eq_left hl.le]

/-- The calculation for an arbitrary convergent integral arc. The norm scale
is explicit, including for zero coefficients. -/
theorem unique_minimum {e φ j : ℕ} (he : 0 < e) (bound : e * j < φ)
    (T : K) (hT : ‖T‖ = Real.exp (-(1 / (φ : ℝ))))
    (a : ℕ → K) (ha : ∀ i, ‖a i‖ ≤ 1) (hj : ‖a j‖ = 1)
    (hlo : ∀ i, i < j → ‖a i‖ ≤ Real.exp (-(1 / (e : ℝ)))) :
    (∀ i, i ≠ j → ‖a i * T^i‖ < ‖a j * T^j‖) ∧
    (∑' i, a i * T^i) ≠ 0 ∧ v (∑' i, a i * T^i) = (j : ℝ) / φ := by
  have hφ : 0 < φ := by omega
  have ht : 0 < ‖T‖ := hT.symm ▸ Real.exp_pos _
  have ht' : ‖T‖ < 1 := by rw [hT, Real.exp_lt_one_iff]; exact neg_neg_of_pos (by positivity)
  have hj' : ‖a j * T^j‖ = Real.exp (-((j : ℝ) / φ)) := by
    rw [norm_mul, norm_pow, hj, one_mul, hT, ← Real.exp_nat_mul]
    congr 1
    ring
  have h (i : ℕ) (hi : i ≠ j) : ‖a i * T^i‖ < ‖a j * T^j‖ := by
    rw [norm_mul, norm_pow]
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht.le ht'.le)).trans_lt ?_
      rw [hj']
      refine (hlo i hlt).trans_lt (Real.exp_lt_exp.mpr (neg_lt_neg ?_))
      rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
      exact_mod_cast bound
    · rw [norm_mul, norm_pow, hj, one_mul]
      exact (mul_le_of_le_one_left (by positivity) (ha i)).trans_lt
        (pow_lt_pow_right_of_lt_one₀ ht ht' hgt)
  have hs : Summable (fun i ↦ a i * T^i) := by
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one ht.le ht')
    intro i
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (ha i)
  have heq := (norm_sum_unique _ hs j (by rw [hj']; exact Real.exp_pos _) h).trans hj'
  refine ⟨h, norm_pos_iff.mp (heq.symm ▸ Real.exp_pos _), ?_⟩
  rw [v, heq, Real.log_exp, neg_neg]

end Valuation

section Trace

open Lagrange

theorem degree_g (F : Type*) [Field F] : (g F).degree = 8 := by
  rw [degree_eq_natDegree (g_monic F).ne_zero, g_degree]
  rfl

variable {F I : Type*} [Field F] [Fintype I]

theorem nodal_g (x : I → F) (hc : Fintype.card I = 8) (hi : Function.Injective x)
    (hr : ∀ i, (g F).IsRoot (x i)) : g F = nodal univ x := by
  apply Polynomial.eq_of_degree_le_of_eval_index_eq univ hi.injOn
  · simp [degree_g, hc]
  · simp [degree_g, hc]
  · rw [(g_monic F).leadingCoeff, nodal_monic.leadingCoeff]
  · intro i h
    exact (hr i).trans (eval_nodal_at_node h).symm

theorem totally_real :
    ∃ x : Fin 8 → ℝ, StrictMono x ∧ (∀ i, 0 < x i) ∧ g ℝ = ∏ i, (X - C (x i)) := by
  obtain ⟨x, hm, hr⟩ := eight_positive_roots
  exact ⟨x, hm, fun i ↦ (hr i).1,
    nodal_g x (Fintype.card_fin 8) hm.injective (fun i ↦ (hr i).2)⟩

/-- Extracting the coefficient at degree seven in the integral remainder
avoids any denominators in the Gram matrix. -/
def moment (n : ℕ) : ℤ := ((X^n : ℤ[X]) %ₘ g ℤ).coeff 7

theorem moment_small (n : ℕ) (hn : n ≤ 7) : moment n = if n = 7 then 1 else 0 := by
  have hd : (g ℤ).degree = 8 := by rw [degree_eq_natDegree (g_monic ℤ).ne_zero, g_degree]; rfl
  unfold moment
  rw [(modByMonic_eq_self_iff (g_monic ℤ)).mpr, coeff_X_pow]
  · simp [eq_comm]
  · rw [hd, degree_X_pow]
    exact_mod_cast (show n < 8 by omega)

/-- Lagrange's coefficient functional in a splitting field. -/
theorem lagrange_trace (x : I → F) (hc : Fintype.card I = 8) (hi : Function.Injective x)
    (hr : ∀ i, (g F).IsRoot (x i)) (n : ℕ) :
    (∑ i, x i ^ n / (g F).derivative.eval (x i)) = (moment n : F) := by
  classical
  let b : F[X] := X ^ n %ₘ g F
  have hm : (moment n : F) = b.coeff 7 := by
    change (Int.castRingHom F) (((X^n : ℤ[X]) %ₘ g ℤ).coeff 7) = _
    rw [← coeff_map, map_modByMonic _ (g_monic ℤ), g_map, Polynomial.map_pow, map_X]
  have hb : b.degree < ↑(#(univ : Finset I)) := by
    simpa only [degree_g, card_univ, hc, Nat.cast_ofNat] using
      degree_modByMonic_lt (X ^ n) (g_monic F)
  have he (i : I) : b.eval (x i) = x i ^ n := by
    rw [← eval_X_pow]
    exact eval₂_modByMonic_eq_self_of_root (f := RingHom.id F) (hr i)
  have hix : Set.InjOn x ↑(univ : Finset I) := hi.injOn
  rw [hm, eq_interpolate hix hb, interpolate_apply, finsetSum_coeff]
  apply sum_congr rfl
  intro i hi'
  rw [coeff_C_mul, he, div_eq_mul_inv, nodal_g x hc hi hr, ← nodalWeight_eq_eval_derivative_nodal hi']
  have hdeg : (Lagrange.basis univ x i).natDegree = 7 := by rw [natDegree_basis hix hi', card_univ, hc]
  rw [← hdeg]
  change _ * _ = _ * (Lagrange.basis univ x i).leadingCoeff
  rw [leadingCoeff_basis hix hi', nodalWeight, prod_inv_distrib]

/-- Field trace in any separable power basis with this minimal polynomial,
including after base change when the degree stays eight. -/
theorem power_basis_trace {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E] (pb : PowerBasis K E)
    (hg : minpoly K pb.gen = g K) (n : ℕ) :
    Algebra.trace K E (pb.gen ^ n / aeval pb.gen (g K).derivative) = (moment n : K) := by
  let D := AlgebraicClosure K
  let x : (E →ₐ[K] D) → D := fun σ ↦ σ pb.gen
  have hc : Fintype.card (E →ₐ[K] D) = 8 := by
    rw [AlgHom.card, pb.finrank, ← pb.natDegree_minpoly, hg, g_degree]
  have hi : Function.Injective x := fun _ _ h ↦ pb.algHom_ext h
  have hr (σ : E →ₐ[K] D) : (g D).IsRoot (x σ) := by
    rw [IsRoot, ← g_map (algebraMap K D), eval_map_algebraMap, ← hg]
    exact (aeval_algHom_apply σ pb.gen _).trans (by rw [minpoly.aeval, map_zero])
  apply (algebraMap K D).injective
  rw [trace_eq_sum_embeddings D, map_intCast, ← lagrange_trace x hc hi hr n]
  apply sum_congr rfl
  intro σ _
  rw [_root_.map_div₀, map_pow, ← aeval_algHom_apply, ← g_map (algebraMap K D),
    derivative_map, eval_map_algebraMap]

open Matrix

def gram (k : ℕ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j ↦ moment (i.val + j.val + k)

theorem gram_anti (i j : Fin 8) (h : i.val + j.val ≤ 7) :
    gram 0 i j = if i.val + j.val = 7 then 1 else 0 :=
  moment_small _ h

/-- Reversing eight columns is an even permutation. -/
theorem det_gram_zero : (gram 0).det = 1 := by
  have hrev (t : Fin 8) : t.rev.val = 7 - t.val := by fin_cases t <;> rfl
  have h : ((gram 0).submatrix id Fin.revPerm).det = 1 := by
    rw [det_of_isLowerTriangular]
    · apply prod_eq_one
      intro i _
      change gram 0 i i.rev = 1
      rw [gram_anti _ _ (by rw [hrev]; omega), hrev, ite_eq_left (by omega)]
    · intro i j hij
      change i < j at hij
      change gram 0 i j.rev = 0
      rw [gram_anti _ _ (by rw [hrev]; omega), hrev, ite_eq_right (by omega)]
  have hr : (Fin.revPerm (n := 8)) =
      Equiv.swap 0 7 * Equiv.swap 1 6 * Equiv.swap 2 5 * Equiv.swap 3 4 := by
    ext i
    fin_cases i <;> rfl
  have hs : Equiv.Perm.sign (Fin.revPerm (n := 8)) = 1 := by
    rw [hr, map_mul, map_mul, map_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]
    simp
  rw [det_permute', hs] at h
  simpa using h

private theorem gram_factor (x : Fin 8 → ℝ) (hi : Function.Injective x)
    (hr : ∀ i, (g ℝ).IsRoot (x i)) (k : ℕ) :
    (gram k).map (Int.castRingHom ℝ) =
      (Matrix.of fun (i t : Fin 8) ↦ x t ^ i.val) *
      diagonal (fun t ↦ x t ^ k / (g ℝ).derivative.eval (x t)) *
      (Matrix.of fun (t j : Fin 8) ↦ x t ^ j.val) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.map_apply, gram, Matrix.of_apply, Int.coe_castRingHom, Matrix.mul_diagonal]
  rw [← lagrange_trace x (Fintype.card_fin 8) hi hr]
  apply sum_congr rfl
  intro t _
  rw [pow_add, pow_add]
  ring

theorem det_gram_one : (gram 1).det = 3 * (gram 0).det := by
  obtain ⟨x, hm, hr⟩ := eight_positive_roots
  have h := fun i ↦ (hr i).2
  have hp : ∏ i, x i = 3 := by
    have ht := congrArg (Polynomial.eval (0 : ℝ)) (nodal_g x (Fintype.card_fin 8) hm.injective h)
    rw [eval_nodal] at ht
    norm_num [g, Finset.prod_neg] at ht
    exact ht.symm
  apply (show Function.Injective (Int.castRingHom ℝ) from Int.cast_injective)
  rw [map_mul, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, gram_factor x hm.injective h,
    gram_factor x hm.injective h, det_mul, det_mul, det_mul, det_mul, det_diagonal, det_diagonal]
  simp only [pow_zero, pow_one, prod_div_distrib, prod_const_one, hp, map_ofNat]
  ring

theorem hermitian_det : (gram 1).det = 3 ∧
    IsUnit ((gram 1).det : ZMod 11) := by
  rw [det_gram_one, det_gram_zero, mul_one]
  exact ⟨rfl, by norm_num; decide⟩

end Trace

section Torsion

open MvPowerSeries
variable {r s : ℕ} [NeZero r] [NeZero s]
variable {O k K : Type*} [CommRing O] [Field k] [NormedField K] [CompleteSpace K]
  [IsUltrametricDist K]

/-- Integer representatives of a rank-one multiplicative arc. -/
def arc (R : Type*) [CommRing R] (a : Fin r → ℕ) (b : Fin s → ℕ)
    (i : Fin r × Fin s) : PowerSeries R :=
  (1 + MvPowerSeries.X ()) ^ (a i.1 * b i.2) - 1

omit [NeZero r] [NeZero s] in
private theorem arc_ok (R : Type*) [CommRing R] (a : Fin r → ℕ) (b : Fin s → ℕ) :
    HasSubst (arc R a b) :=
  subst_ok (fun i ↦ by simp [arc])

def liftDirection {l : ℕ} [NeZero l] (q : ℕ) (a : Fin l → ℕ) (i : Fin l) : ℕ :=
  a 0 + if i = 0 then 0 else q * a i

theorem lift_direction_congr {l : ℕ} [NeZero l] {a : Fin l → ℕ} (h : a 0 = 1)
    (q : ℕ) : liftDirection q a 0 = 1 ∧ ∀ i, liftDirection q a i ≡ 1 [MOD q] := by
  refine ⟨by simp [liftDirection, h], fun i ↦ ?_⟩
  by_cases hi : i = 0 <;> simp [liftDirection, hi, h, Nat.ModEq]

omit [NeZero r] [NeZero s] in
private theorem arc_axis (a : Fin r → ℕ) (b : Fin s → ℕ) (q : ℕ)
    (o : Fin r × Fin s → Fin r × Fin s) (i : Fin r × Fin s) :
    subst (arc O a b) (axis (R := O) o q i) =
      (1 + MvPowerSeries.X ()) ^ (a (o i).1 * b (o i).2 +
        if o i = i then 0 else a i.1 * b i.2 * q) - 1 := by
  have hz := arc_ok O a b
  have hadd (x : PowerSeries O) : 1 + (x - 1) = x := by abel
  rw [← substAlgHom_apply hz]
  by_cases h : o i = i
  · simp only [axis, h, ite_true, substAlgHom_X hz, add_zero, arc]
  · simp only [axis, ite_eq_right h, _root_.map_sub, _root_.map_mul, _root_.map_add,
      _root_.map_pow, map_one, substAlgHom_X hz, arc, hadd, pow_add, pow_mul]

theorem tensor_arc (p u : ℕ) (a : Fin r → ℕ) (b : Fin s → ℕ)
    (f : MvPowerSeries (Fin r × Fin s) O) :
    subst (arc O a b) (tensor p u f) =
    subst (arc O (liftDirection (p^u) a) (liftDirection (p^u) b)) f := by
  have hc : (fun i ↦ subst (arc O a b)
      (axis (R := O) (fun j : Fin r × Fin s ↦ (j.1, 0)) (p^u) i)) =
      arc O a (liftDirection (p^u) b) := by
    funext t
    obtain ⟨i, j⟩ := t
    rw [arc_axis]
    by_cases hj : j = 0
    · simp [arc, liftDirection, hj]
    · simp [arc, liftDirection, hj, Ne.symm hj, mul_add, mul_assoc, mul_comm]
  have hr : (fun i ↦ subst (arc O a (liftDirection (p^u) b))
      (axis (R := O) (fun j : Fin r × Fin s ↦ (0, j.2)) (p^u) i)) =
      arc O (liftDirection (p^u) a) (liftDirection (p^u) b) := by
    funext t
    obtain ⟨i, j⟩ := t
    rw [arc_axis]
    by_cases hi : i = 0
    · simp [arc, liftDirection, hi]
    · simp [arc, liftDirection, hi, Ne.symm hi, add_mul, mul_assoc, mul_comm, mul_left_comm]
  unfold tensor
  rw [subst_comp_subst_apply (subst_ok (axis_zero _ _)) (arc_ok O a b), hc,
    subst_comp_subst_apply (subst_ok (axis_zero _ _)) (arc_ok O _ _), hr]

/-- The only rank-one test input. Both the order budget and the resulting
one-variable bound are exposed, so the finite list can be supplied independently. -/
def ModPTest (k : Type*) [Field k] (r s : ℕ) [NeZero r] [NeZero s] (N B : ℕ) : Prop :=
  ∀ F : MvPowerSeries (Fin r × Fin s) k, F.order ≤ N →
    ∃ (a : Fin r → ℕ) (b : Fin s → ℕ), a 0 = 1 ∧ b 0 = 1 ∧
      ∃ j ≤ B, PowerSeries.order (subst (arc k a b) F) = j

/-- Evaluate along the integral arc at the cyclotomic parameter. -/
def atPoint (ι : O →+* K) (ζ : K) (f : MvPowerSeries (Fin r × Fin s) O)
    (a : Fin r → ℕ) (b : Fin s → ℕ) : K :=
  ∑' n, ι (PowerSeries.coeff n (subst (arc O a b) f)) * (ζ - 1)^n

/-- Norm hypotheses express integrality, and the valuation gap for the
kernel of reduction. The ramification index and torsion level are independent. -/
theorem torsion_of_mod_p_test (p m u e d B : ℕ) [Fact p.Prime] [CharP k p]
    (ρ : O →+* k) (ι : O →+* K) (ζ : K) (he : 0 < e)
    (hζ : ‖ζ - 1‖ = Real.exp (-(1 / (Nat.totient (p^m) : ℝ))))
    (hint : ∀ c, ‖ι c‖ ≤ 1) (hunit : ∀ c, ρ c ≠ 0 → ‖ι c‖ = 1)
    (hker : ∀ c, ρ c = 0 → ‖ι c‖ ≤ Real.exp (-(1 / (e : ℝ))))
    (test : ModPTest k r s (p^(2*u) * d) B) (level : e * B < Nat.totient (p^m))
    (f : MvPowerSeries (Fin r × Fin s) O) (hd : (f.map ρ).order ≤ d) :
    ∃ (a : Fin r → ℕ) (b : Fin s → ℕ), a 0 = 1 ∧ b 0 = 1 ∧
      (∀ i, a i ≡ 1 [MOD p^u]) ∧ (∀ i, b i ≡ 1 [MOD p^u]) ∧
      atPoint ι ζ f a b ≠ 0 ∧ v (atPoint ι ζ f a b) ≤ (B : ℝ) / Nat.totient (p^m) := by
  have horder : (tensor p u (f.map ρ)).order ≤ ↑(p^(2*u) * d) := by
    refine (tensor_order p u _).trans ?_
    simpa only [nsmul_eq_mul, Nat.cast_mul] using nsmul_le_nsmul_right hd (p^(2*u))
  obtain ⟨a, b, ha, hb, j, hj, h⟩ := test _ horder
  rw [tensor_arc] at h
  let A := liftDirection (p^u) a
  let B' := liftDirection (p^u) b
  let ψ : PowerSeries O := subst (arc O A B') f
  have hmap : PowerSeries.map ρ ψ = subst (arc k A B') (f.map ρ) := by
    change (subst (arc O A B') f).map ρ = _
    rw [map_subst (arc_ok O A B')]
    simp only [arc, _root_.map_sub, _root_.map_pow, _root_.map_add, map_one, MvPowerSeries.map_X]
    rfl
  change PowerSeries.order (subst (arc k A B') (f.map ρ)) = _ at h
  rw [← hmap, PowerSeries.order_eq_nat] at h
  simp only [PowerSeries.coeff_map] at h
  have hh := unique_minimum he ((Nat.mul_le_mul_left e hj).trans_lt level) (ζ - 1) hζ
    (fun n ↦ ι (PowerSeries.coeff n ψ)) (fun _ ↦ hint _) (hunit _ h.1)
      (fun i hi ↦ hker _ (h.2 i hi))
  have hA := lift_direction_congr ha (p^u)
  have hB := lift_direction_congr hb (p^u)
  refine ⟨A, B', hA.1, hB.1, hA.2, hB.2, hh.2.1, hh.2.2.trans_le ?_⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast hj) (by positivity)

end Torsion

section Coordinates

open MvPowerSeries
variable {σ k : Type*} [Field k]

private theorem exponent_induction (P : (σ →₀ ℕ) → Prop) (zero : P 0)
    (step : ∀ d i, P d → P (d + Finsupp.single i 1)) (d : σ →₀ ℕ) : P d := by
  induction d using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n d _ _ ih =>
    have h (m : ℕ) : P (d + Finsupp.single i m) := by
      induction m with
      | zero => simpa using ih
      | succ m h => rw [Finsupp.single_add, ← add_assoc]; exact step _ i h
    exact h _

private theorem translated_degree (c : σ → k) (P : MvPolynomial σ k) :
    (MvPolynomial.aeval (fun i ↦ MvPolynomial.C (c i) + MvPolynomial.X i) P).totalDegree ≤
      P.totalDegree := by
  let y := fun i ↦ MvPolynomial.C (c i) + MvPolynomial.X i
  have hy (i : σ) : (y i).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (by simp)
  have hm (d : σ →₀ ℕ) (a : k) :
      (MvPolynomial.aeval y (MvPolynomial.monomial d a)).totalDegree ≤ d.degree := by
    induction d using exponent_induction with
    | zero => simp [MvPolynomial.monomial_zero', MvPolynomial.algebraMap_eq]
    | step d i ih =>
      rw [MvPolynomial.monomial_add_single, pow_one, map_mul, MvPolynomial.aeval_X,
        map_add, Finsupp.degree_single]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ih (hy i))
  change (MvPolynomial.aeval y P).totalDegree ≤ _
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  exact fun d hd ↦ (hm _ _).trans (MvPolynomial.le_totalDegree hd)

/-- An inverse on linear terms, expressed as composition modulo terms of
order two. The series `w` need only invert the first jet. -/
def InvertibleLinearPart (z : σ → MvPowerSeries σ k) : Prop :=
  ∃ w : σ → MvPowerSeries σ k, (∀ i, (w i).constantCoeff = 0) ∧
    ∀ i, 2 ≤ (subst w (z i) - MvPowerSeries.C (z i).constantCoeff - MvPowerSeries.X i).order

private theorem tangent_monomial (y : σ → MvPowerSeries σ k)
    (hy : ∀ i, 2 ≤ (y i - MvPowerSeries.X i).order) (d : σ →₀ ℕ) (a : k) :
    (d.degree : ℕ∞) + 1 ≤
      (MvPolynomial.aeval y (MvPolynomial.monomial d a) -
        MvPowerSeries.monomial d a).order := by
  classical
  induction d using exponent_induction with
  | zero =>
    rw [MvPolynomial.monomial_zero', MvPolynomial.aeval_C]
    change _ ≤ (MvPowerSeries.C a - MvPowerSeries.C a : MvPowerSeries σ k).order
    simp
  | step d i ih =>
    have h1 : 1 ≤ (y i).order := by
      have h0 := one_le_order_iff_constCoeff_eq_zero.mp
        ((show (1 : ℕ∞) ≤ 2 by decide).trans (hy i))
      exact one_le_order_iff_constCoeff_eq_zero.mpr (by simpa using h0)
    have hd : (d.degree : ℕ∞) ≤ (MvPowerSeries.monomial d a).order := by
      rw [order_monomial]
      split <;> simp
    let A := MvPolynomial.aeval y (MvPolynomial.monomial d a)
    let B := MvPowerSeries.monomial d a
    rw [← MvPolynomial.coe_monomial, MvPolynomial.monomial_add_single, pow_one, map_mul,
      MvPolynomial.aeval_X, MvPolynomial.coe_mul, MvPolynomial.coe_monomial,
      MvPolynomial.coe_X, map_add, Finsupp.degree_single, Nat.cast_add, Nat.cast_one]
    change _ ≤ (A * y i - B * MvPowerSeries.X i).order
    rw [show A * y i - B * MvPowerSeries.X i =
      (A - B) * y i + B * (y i - MvPowerSeries.X i) by ring]
    refine le_trans (le_min ?_ ?_) min_order_le_add
    · exact (add_le_add ih h1).trans le_order_mul
    · rw [add_assoc, one_add_one_eq_two]
      exact (add_le_add hd (hy i)).trans le_order_mul

private theorem tangent_order (y : σ → MvPowerSeries σ k)
    (hy : ∀ i, 2 ≤ (y i - MvPowerSeries.X i).order) (P : MvPolynomial σ k) (hp : P ≠ 0) :
    (MvPolynomial.aeval y P).order ≤ P.totalDegree := by
  classical
  obtain ⟨d, hd, hmin⟩ := P.support.exists_min_image Finsupp.degree
    (MvPolynomial.support_nonempty.mpr hp)
  have he (m : σ →₀ ℕ) (hm : m ∈ P.support) :
      MvPowerSeries.coeff d (MvPolynomial.aeval y (MvPolynomial.monomial m (P.coeff m))) =
      MvPowerSeries.coeff d (MvPowerSeries.monomial m (P.coeff m)) := by
    rw [← sub_eq_zero, ← map_sub]
    apply coeff_of_lt_order
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_of_le (hmin m hm))
      (tangent_monomial y hy m _)
  have hne : MvPowerSeries.coeff d (MvPolynomial.aeval y P) ≠ 0 := by
    rw [P.as_sum, map_sum, map_sum, sum_congr rfl he, sum_eq_single_of_mem d hd,
      MvPowerSeries.coeff_monomial_same]
    · exact MvPolynomial.mem_support_iff.mp hd
    · exact fun m _ h ↦ MvPowerSeries.coeff_monomial_ne h.symm _
  exact (order_le hne).trans (Nat.cast_le.mpr (MvPolynomial.le_totalDegree hd))

/-- Constants are unrestricted. Translation is injective by the opposite translation. -/
theorem coordinate_order [Finite σ] (z : σ → MvPowerSeries σ k) (hz : InvertibleLinearPart z)
    (P : MvPolynomial σ k) (hp : P ≠ 0) :
    (MvPolynomial.aeval z P).order ≤ P.totalDegree := by
  obtain ⟨w, hw, hi⟩ := hz
  let c := fun i ↦ (z i).constantCoeff
  let Q := MvPolynomial.aeval (fun i ↦ MvPolynomial.C (c i) + MvPolynomial.X i) P
  have hQ : Q ≠ 0 := by
    intro h
    have h' := congrArg (MvPolynomial.aeval
      (fun i ↦ MvPolynomial.X i - MvPolynomial.C (c i))) h
    unfold Q at h'
    rw [MvPolynomial.comp_aeval_apply, map_zero] at h'
    apply hp
    simpa [MvPolynomial.algebraMap_eq, add_sub_cancel, MvPolynomial.aeval_X_left_apply] using h'
  let y := fun i ↦ subst w (z i) - MvPowerSeries.C (c i)
  have he : subst w (MvPolynomial.aeval z P) = MvPolynomial.aeval y Q := by
    rw [← substAlgHom_apply (subst_ok hw), MvPolynomial.comp_aeval_apply]
    unfold Q
    rw [MvPolynomial.comp_aeval_apply]
    have hc (a : k) : algebraMap k (MvPowerSeries σ k) a = MvPowerSeries.C a := rfl
    simp [y, hc]
  refine (order_subst_ge hw _).trans ?_
  rw [he]
  exact (tangent_order y hi Q hQ).trans (Nat.cast_le.mpr (translated_degree c P))

end Coordinates

section IntegralCoordinates

variable {σ O k K : Type*} [CommRing O] [Field k] [NormedField K] [CompleteSpace K]
  [IsUltrametricDist K]

theorem reduce_coordinates (ρ : O →+* k) (z : σ → MvPowerSeries σ O) (P : MvPolynomial σ O) :
    MvPowerSeries.map ρ (MvPolynomial.aeval z P) =
      MvPolynomial.aeval (fun i ↦ MvPowerSeries.map ρ (z i)) (P.map ρ) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.map_C, MvPolynomial.aeval_C]
    exact MvPowerSeries.map_C ρ a
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X, map_mul, hp, map_mul,
      MvPolynomial.map_X, map_mul, MvPolynomial.aeval_X]

/-- The polynomial is in primitive integral normalization. There is no
restriction on the constant terms of the integral coordinates. -/
theorem torsion_coordinates {r s : ℕ} [NeZero r] [NeZero s]
    (p m u e d B : ℕ) [Fact p.Prime] [CharP k p]
    (ρ : O →+* k) (ι : O →+* K) (ζ : K) (he : 0 < e)
    (hζ : ‖ζ - 1‖ = Real.exp (-(1 / (Nat.totient (p^m) : ℝ))))
    (hint : ∀ c, ‖ι c‖ ≤ 1) (hunit : ∀ c, ρ c ≠ 0 → ‖ι c‖ = 1)
    (hker : ∀ c, ρ c = 0 → ‖ι c‖ ≤ Real.exp (-(1 / (e : ℝ))))
    (test : ModPTest k r s (p^(2*u) * d) B) (level : e * B < Nat.totient (p^m))
    (z : Fin r × Fin s → MvPowerSeries (Fin r × Fin s) O)
    (hz : InvertibleLinearPart (fun i ↦ MvPowerSeries.map ρ (z i)))
    (P : MvPolynomial (Fin r × Fin s) O) (hp : P.map ρ ≠ 0) (hd : P.totalDegree ≤ d) :
    ∃ (a : Fin r → ℕ) (b : Fin s → ℕ), a 0 = 1 ∧ b 0 = 1 ∧
      (∀ i, a i ≡ 1 [MOD p^u]) ∧ (∀ i, b i ≡ 1 [MOD p^u]) ∧
      atPoint ι ζ (MvPolynomial.aeval z P) a b ≠ 0 ∧
      v (atPoint ι ζ (MvPolynomial.aeval z P) a b) ≤ (B : ℝ) / Nat.totient (p^m) := by
  apply torsion_of_mod_p_test p m u e d B ρ ι ζ he hζ hint hunit hker test level
  rw [reduce_coordinates]
  exact (coordinate_order _ hz _ hp).trans (Nat.cast_le.mpr
    ((show (P.map ρ).totalDegree ≤ P.totalDegree from
      Finset.sup_mono (MvPolynomial.support_map_subset ρ P)).trans hd))

end IntegralCoordinates

section LocalSplit

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem small_iff_reduce_zero (a : ℤ_[11]) :
    ‖a‖ < 1 ↔ PadicInt.toZMod a = 0 := by
  rw [← PadicInt.not_isUnit_iff, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

private theorem lift_simple (P : ℤ_[11][X]) (r : ZMod 11)
    (hr : (P.map PadicInt.toZMod).eval r = 0)
    (hd : (P.map PadicInt.toZMod).derivative.eval r ≠ 0) :
    ∃ z : ℤ_[11], PadicInt.toZMod z = r ∧ P.eval z = 0 := by
  let a : ℤ_[11] := r.val
  have ha : PadicInt.toZMod a = r := by simp [a]
  have hP : ‖aeval a P‖ < 1 := by
    rw [small_iff_reduce_zero, coe_aeval_eq_eval, ← eval_map_apply, ha, hr]
  have hD : ‖aeval a P.derivative‖ = 1 := by
    rw [← PadicInt.isUnit_iff, ← not_not (a := IsUnit _), PadicInt.not_isUnit_iff,
      small_iff_reduce_zero, coe_aeval_eq_eval, ← eval_map_apply, ← derivative_map, ha]
    exact hd
  obtain ⟨z, hz, hdist, _⟩ := hensels_lemma
    (show ‖aeval a P‖ < ‖aeval a P.derivative‖^2 by rw [hD, one_pow]; exact hP)
  rw [hD, small_iff_reduce_zero, map_sub, ha, sub_eq_zero] at hdist
  exact ⟨z, hdist, by simpa only [coe_aeval_eq_eval] using hz⟩

private theorem unit_difference {x y : ℤ_[11]} (h : PadicInt.toZMod x ≠ PadicInt.toZMod y) :
    IsUnit (x - y) := by
  by_contra hn
  exact h (sub_eq_zero.mp (by rw [← map_sub, ← small_iff_reduce_zero]; exact PadicInt.not_isUnit_iff.mp hn))

/-- Lifting the eight factors and the two quadratic embeddings at eleven. -/
theorem split_padic :
    ∃ (x : Fin 8 → ℤ_[11]) (δ : ℤ_[11]), (∀ i, PadicInt.toZMod (x i) = roots11 i) ∧
    (∀ i, (g ℤ_[11]).IsRoot (x i)) ∧ (∀ i j, i ≠ j → IsUnit (x i - x j)) ∧
    δ ^ 2 = -7 ∧ PadicInt.toZMod δ = 2 ∧ IsUnit (δ - -δ) := by
  have h (i : Fin 8) : ∃ z : ℤ_[11], PadicInt.toZMod z = roots11 i ∧ (g ℤ_[11]).eval z = 0 := by
    have hr : (g (ZMod 11)).eval (roots11 i) = 0 := by
      rw [split11.1]
      exact Lagrange.eval_nodal_at_node (mem_univ i)
    apply lift_simple
    · rw [g_map]; exact hr
    · rw [g_map]
      exact split11.2.2.1.eval₂_derivative_ne_zero (RingHom.id _) hr
  choose x hx hg using h
  obtain ⟨δ, hδ, hd⟩ := lift_simple (X^2 + C 7) 2
    (by rw [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_C, map_ofNat,
            eval_add, eval_pow, eval_X, eval_C]; decide)
    (by simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_C, derivative_add,
                   derivative_C, derivative_X_pow, add_zero, eval_mul, eval_C, eval_pow, eval_X]; decide)
  refine ⟨x, δ, hx, hg, fun i j hij ↦ unit_difference ?_, ?_, hδ, unit_difference ?_⟩
  · rw [hx, hx]; exact split11.2.1.ne hij
  · simpa [eq_neg_iff_add_eq_zero] using hd
  · rw [map_neg, hδ]; decide

/-- Unit separation gives integral interpolation in the product, with no
denominators outside the coefficient ring. -/
private theorem integral_interpolation (x : Fin 8 → ℤ_[11])
    (hx : ∀ i j, i ≠ j → IsUnit (x i - x j)) (y : Fin 8 → ℤ_[11]) :
    ∃ b : ℤ_[11][X], ∀ i, b.eval (x i) = y i := by
  classical
  let f (i : Fin 8) := Lagrange.nodal (univ.erase i) x
  have hu (i : Fin 8) : IsUnit ((f i).eval (x i)) := by
    unfold f
    rw [Lagrange.eval_nodal]
    exact IsUnit.prod_iff.mpr fun j hj ↦ hx i j (mem_erase.mp hj).1.symm
  refine ⟨∑ i, C (y i * ↑(hu i).unit⁻¹) * f i, fun i ↦ ?_⟩
  rw [eval_finsetSum, sum_eq_single_of_mem i (mem_univ i)]
  · rw [eval_mul, eval_C, mul_assoc, (hu i).val_inv_mul, mul_one]
  · intro j _ hji
    rw [eval_mul, show (f j).eval (x i) = 0 from
      Lagrange.eval_nodal_at_node (mem_erase.mpr ⟨hji.symm, mem_univ i⟩), mul_zero]

/-- In the two split quadratic components, the order generated by ξ and δ
fills the whole product of sixteen integer rings. -/
theorem maximal_at_eleven :
    ∃ (x : Fin 8 → ℤ_[11]) (δ : ℤ_[11]), (∀ i, (g ℤ_[11]).IsRoot (x i)) ∧ δ^2 = -7 ∧
    ∀ y z : Fin 8 → ℤ_[11], ∃ A B : ℤ_[11][X], ∀ i,
      A.eval (x i) + δ * B.eval (x i) = y i ∧ A.eval (x i) - δ * B.eval (x i) = z i := by
  obtain ⟨x, δ, _, hg, hx, hd, _, hδ⟩ := split_padic
  refine ⟨x, δ, hg, hd, fun y z ↦ ?_⟩
  let b := fun i ↦ ↑hδ.unit⁻¹ * (y i - z i)
  obtain ⟨B, hB⟩ := integral_interpolation x hx b
  obtain ⟨A, hA⟩ := integral_interpolation x hx (fun i ↦ y i - δ * b i)
  refine ⟨A, B, fun i ↦ ?_⟩
  have h : (δ - -δ) * b i = y i - z i := by
    unfold b
    rw [← mul_assoc, hδ.mul_val_inv, one_mul]
  rw [hA, hB]
  exact ⟨sub_add_cancel _ _, by linear_combination -h⟩

end LocalSplit

section Monomials
open MvPowerSeries
variable {r s : ℕ} [NeZero r] [NeZero s] {k : Type*} [Field k]

theorem tensor_injective (p u : ℕ) [Fact p.Prime] [CharP k p] :
    Function.Injective (tensor (r := r) (s := s) (R := k) p u) := by
  intro f g he
  have ht := tensor_order p u (f - g)
  have hz : tensor p u (f - g) = 0 := by
    unfold tensor
    rw [subst_sub (subst_ok (axis_zero _ _)), subst_sub (subst_ok (axis_zero _ _))]
    exact sub_eq_zero.mpr he
  rw [hz, order_zero, top_le_iff] at ht
  by_contra h
  have hfin : (f - g).order ≠ ⊤ := order_eq_top_iff.not.mpr (sub_ne_zero.mpr h)
  rw [← ENat.natCast_toNat_eq_self.mpr hfin, nsmul_eq_mul, ← Nat.cast_mul] at ht
  exact ENat.natCast_ne_top _ ht

theorem tensor_monomials_ne (p u : ℕ) [Fact p.Prime] [CharP k p]
    {a b : (Fin r × Fin s) →₀ ℕ} (hab : a ≠ b) :
    tensor p u (MvPowerSeries.monomial a (1 : k)) ≠
      tensor p u (MvPowerSeries.monomial b (1 : k)) := by
  apply (tensor_injective p u).ne
  intro he
  have h := congrArg (MvPowerSeries.coeff a) he
  rw [MvPowerSeries.coeff_monomial_same, MvPowerSeries.coeff_monomial_ne hab] at h
  exact one_ne_zero h

end Monomials

section Cyclotomic

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem primitive_distance_le {n : ℕ} [NeZero n] {x y : K}
    (hx : IsPrimitiveRoot x n) (hy : IsPrimitiveRoot y n) : ‖y - 1‖ ≤ ‖x - 1‖ := by
  have h1 : ‖x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne n)).mp
    (by rw [← norm_pow, hx.pow_eq_one, norm_one])
  obtain ⟨i, _, he⟩ := hx.eq_pow_of_pow_eq_one hy.pow_eq_one
  rw [← he, ← geom_sum_mul, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    fun j _ ↦ by simp [norm_pow, h1]

/-- Every primitive conjugate has the same distance from one, since
each is an integral power of each other. Their product at one is p. -/
theorem cyclotomic_parameter {p m : ℕ} [Fact p.Prime] (hm : 0 < m) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p^m)) (hp : ‖(p : K)‖ = Real.exp (-1)) :
    ‖ζ - 1‖ = Real.exp (-(1 / (Nat.totient (p^m) : ℝ))) := by
  classical
  have hn : 0 < p^m := pow_pos (Fact.out : Nat.Prime p).pos _
  let : NeZero (p^m) := ⟨hn.ne'⟩
  have hφ := Nat.totient_pos.mpr hn
  have hprod : (cyclotomic (p^m) K).eval 1 = (p : K) := by
    cases m with
    | zero => omega
    | succ m => exact eval_one_cyclotomic_prime_pow m
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod] at hprod
  have hnorm := congrArg norm hprod
  rw [norm_prod, hp] at hnorm
  have he (y : K) (hy : y ∈ primitiveRoots (p^m) K) :
      ‖(X - C y).eval 1‖ = ‖ζ - 1‖ := by
    have hy' := (mem_primitiveRoots hn).mp hy
    rw [eval_sub, eval_X, eval_C, norm_sub_rev]
    exact le_antisymm (primitive_distance_le hζ hy') (primitive_distance_le hy' hζ)
  rw [prod_congr rfl he, prod_const, hζ.card_primitiveRoots] at hnorm
  apply (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le hφ.ne').mp
  rw [hnorm, ← Real.exp_nat_mul]
  congr 1
  have hx : (Nat.totient (p^m) : ℝ) ≠ 0 := by positivity
  field_simp

omit [IsUltrametricDist K] in
theorem arc_at_parameter (ζ : K) (n : ℕ) :
    (1 + (ζ - 1)) ^ n - 1 = ζ ^ n - 1 := by rw [show 1 + (ζ - 1) = ζ by abel]

end Cyclotomic

/-- A polynomial over the fraction field can be divided by a coefficient
of largest absolute value. Its degree does not increase and its reduction
is nonzero for every residue homomorphism. -/
theorem primitive_normalization {σ O F k : Type*} [CommRing O] [IsDomain O]
    [ValuationRing O] [Field F] [Algebra O F] [IsFractionRing O F] [Field k]
    (ρ : O →+* k) (P : MvPolynomial σ F) (hp : P ≠ 0) :
    ∃ (c : F) (Q : MvPolynomial σ O), c ≠ 0 ∧ Q.map (algebraMap O F) = c • P ∧
      Q.map ρ ≠ 0 ∧ Q.totalDegree ≤ P.totalDegree := by
  classical
  let w := ValuationRing.valuation O F
  obtain ⟨m, hm, hmax⟩ := P.support.exists_max_image (fun d ↦ w (P.coeff d))
    (MvPolynomial.support_nonempty.mpr hp)
  have hcm : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hn (d : σ →₀ ℕ) : ∃ a : O, algebraMap O F a = P.coeff d / P.coeff m := by
    apply (ValuationRing.mem_integer_iff O F _).mp
    change w _ ≤ 1
    rw [Valuation.map_div, div_le_one₀ (w.pos_iff.mpr hcm)]
    by_cases hd : d ∈ P.support
    · exact hmax _ hd
    · rw [MvPolynomial.mem_support_iff, not_not] at hd
      rw [hd, map_zero]; exact zero_le
  choose a ha using hn
  let Q := ∑ d ∈ P.support, MvPolynomial.monomial d (a d)
  have hQ : Q.map (algebraMap O F) = (P.coeff m)⁻¹ • P := by
    unfold Q
    rw [map_sum]
    conv_rhs => arg 2; rw [P.as_sum]
    rw [Finset.smul_sum]
    apply sum_congr rfl
    intro d _
    rw [MvPolynomial.map_monomial, ha, MvPolynomial.smul_monomial, smul_eq_mul,
      div_eq_mul_inv, mul_comm]
  have hc (d : σ →₀ ℕ) : algebraMap O F (Q.coeff d) = (P.coeff m)⁻¹ * P.coeff d := by
    rw [← MvPolynomial.coeff_map, hQ, MvPolynomial.coeff_smul, smul_eq_mul]
  refine ⟨_, Q, inv_ne_zero hcm, hQ, ?_, ?_⟩
  · have hm' : Q.coeff m = 1 := by
      apply IsFractionRing.injective O F
      rw [hc, inv_mul_cancel₀ hcm, map_one]
    intro he
    have h := congrArg (fun P : MvPolynomial σ k ↦ P.coeff m) he
    rw [MvPolynomial.coeff_map, hm', map_one, AddMonoidAlgebra.coeff_zero] at h
    exact one_ne_zero h
  · have hs : Q.support ⊆ P.support := by
      intro d hd
      rw [MvPolynomial.mem_support_iff] at hd ⊢
      intro he
      apply hd
      apply IsFractionRing.injective O F
      rw [hc, he, mul_zero, map_zero]
    exact Finset.sup_mono hs

/-- The evaluation by arcs has exactly the coordinates of the torsion point. -/
theorem atPoint_X {O K : Type*} [CommRing O] [NormedField K] {r s : ℕ}
    (ι : O →+* K) (ζ : K) (a : Fin r → ℕ) (b : Fin s → ℕ) (i : Fin r × Fin s) :
    atPoint ι ζ (MvPowerSeries.X i) a b = ζ ^ (a i.1 * b i.2) - 1 := by
  let P : O[X] := (1 + X) ^ (a i.1 * b i.2) - 1
  have h : arc O a b i = (P : PowerSeries O) := by
    simp only [P, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X,
      Polynomial.coe_one, PowerSeries.X_apply, arc]
  unfold atPoint
  simp only [MvPowerSeries.subst_X (arc_ok O a b), h, Polynomial.coeff_coe]
  rw [tsum_eq_sum (s := P.support) (fun n hn ↦ by rw [notMem_support_iff.mp hn, map_zero, zero_mul])]
  change P.sum (fun n c ↦ ι c * (ζ - 1)^n) = _
  rw [← eval₂_eq_sum]
  simp only [P, eval₂_sub, eval₂_pow, eval₂_add, eval₂_one, eval₂_X, arc_at_parameter]

section Summary

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance : Fact (Nat.Prime 53) := ⟨by decide⟩

theorem irreducible_rational : Irreducible (g ℚ) := by
  have h : Irreducible (g ℤ) :=
    Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 5)) _
      (g_monic ℤ) (by rw [g_map]; exact irreducible5)
  simpa only [g_map] using
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (g_monic ℤ).isPrimitive).mp h

/-- Arithmetic certificates independent of the level, the coefficient DVR,
and the rank-one test. The permutation conclusion takes the cycle witnesses
as input, separating it from the arithmetic of reduction. -/
structure CentreFacts : Prop where
  realRoots : ∃ x : Fin 8 → ℝ, StrictMono x ∧ (∀ i, 0 < x i) ∧ g ℝ = ∏ i, (X - C (x i))
  rational : Irreducible (g ℚ)
  mod5 : Irreducible (g (ZMod 5)) ∧ (g (ZMod 5)).natDegree = 8
  mod19 : g (ZMod 19) = (X - 8) * f19 ∧
    Irreducible (X - 8 : (ZMod 19)[X]) ∧ Irreducible f19 ∧
    (X - 8 : (ZMod 19)[X]).natDegree = 1 ∧ f19.natDegree = 7
  mod53 : g (ZMod 53) = q53 * r53 * s53 ∧ Irreducible q53 ∧ Irreducible r53 ∧ Irreducible s53 ∧
    q53.natDegree = 2 ∧ r53.natDegree = 3 ∧ s53.natDegree = 3
  squarefree : Squarefree (g (ZMod 5)) ∧ Squarefree (g (ZMod 19)) ∧
    Squarefree (g (ZMod 53)) ∧ Squarefree (g (ZMod 11))
  cycles : ∀ (G : Subgroup (Equiv.Perm (Fin 8))) {a b c : Equiv.Perm (Fin 8)},
    a ∈ G → b ∈ G → c ∈ G → a.cycleType = {8} → b.cycleType = {7} →
      c.cycleType = {2, 3, 3} → G = ⊤
  mod11 : g (ZMod 11) = ∏ i, (X - C (roots11 i)) ∧ Function.Injective roots11 ∧
    (g (ZMod 11)).Separable ∧ (-7 : ZMod 11) = 2^2
  localOrder : ∃ (x : Fin 8 → ℤ_[11]) (δ : ℤ_[11]), (∀ i, (g ℤ_[11]).IsRoot (x i)) ∧ δ^2 = -7 ∧
    ∀ y z : Fin 8 → ℤ_[11], ∃ A B : ℤ_[11][X], ∀ i,
      A.eval (x i) + δ * B.eval (x i) = y i ∧ A.eval (x i) - δ * B.eval (x i) = z i
  trace : ∀ {K E : Type} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    [Algebra.IsSeparable K E] (pb : PowerBasis K E), minpoly K pb.gen = g K → ∀ n : ℕ,
    Algebra.trace K E (pb.gen ^ n / aeval pb.gen (g K).derivative) = (moment n : K)
  anti : ∀ i j : Fin 8, i.val + j.val ≤ 7 → gram 0 i j = if i.val + j.val = 7 then 1 else 0
  det0 : (gram 0).det = 1
  det1 : (gram 1).det = 3 ∧ IsUnit ((gram 1).det : ZMod 11)
  eighth : ∀ {u : ℕ}, 1 ≤ u → ∀ y : ℤ_[11], Principal u y →
    ∃! z : ℤ_[11], Principal u z ∧ z ^ 8 = y
  parameters : ∀ {u : ℕ}, 1 ≤ u → ∀ a b : Fin 4 → ℤ_[11]ˣ,
    (∀ i, Principal u (a i)) → (∀ i, Principal u (b i)) →
    ∃ l : ℤ_[11]ˣ, Principal u l ∧ l ^ 8 = (∏ i, a i) / (∏ i, b i) ∧
      (let t := fun i ↦ l / a i
       let w := fun j ↦ l * b j
       (∀ i, Principal u (t i) ∧ Principal u (w i)) ∧
       (∏ i, t i * w i) = 1 ∧ ∀ i j, (t i)⁻¹ * w j = a i * b j)

theorem centre_facts : CentreFacts where
  realRoots := totally_real
  rational := irreducible_rational
  mod5 := ⟨irreducible5, g_degree _⟩
  mod19 := factor19
  mod53 := factor53
  squarefree := squarefree_reductions
  cycles := symmetric_of_cycles
  mod11 := split11
  localOrder := maximal_at_eleven
  trace := @power_basis_trace
  anti := gram_anti
  det0 := det_gram_zero
  det1 := hermitian_det
  eighth := @hensel_eighth
  parameters := @torus_parameters

/-- With the norm scaled by `‖p‖ = exp(-1)`, a primitive root supplies
the required valuation without any auxiliary cyclotomic estimate. -/
theorem rt_a2_main {O k K : Type*} [CommRing O] [Field k] [NormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {r s : ℕ} [NeZero r] [NeZero s]
    (p m u e d B : ℕ) [Fact p.Prime] [CharP k p]
    (ρ : O →+* k) (ι : O →+* K) (ζ : K) (hm : 0 < m) (he : 0 < e)
    (hζ : IsPrimitiveRoot ζ (p^m)) (hp : ‖(p : K)‖ = Real.exp (-1))
    (hint : ∀ c, ‖ι c‖ ≤ 1) (hunit : ∀ c, ρ c ≠ 0 → ‖ι c‖ = 1)
    (hker : ∀ c, ρ c = 0 → ‖ι c‖ ≤ Real.exp (-(1 / (e : ℝ))))
    (test : ModPTest k r s (p^(2*u) * d) B) (level : e * B < Nat.totient (p^m))
    (f : MvPowerSeries (Fin r × Fin s) O) (hd : (f.map ρ).order ≤ d) :
    CentreFacts ∧
    ∃ (a : Fin r → ℕ) (b : Fin s → ℕ), a 0 = 1 ∧ b 0 = 1 ∧
      (∀ i, a i ≡ 1 [MOD p^u]) ∧ (∀ i, b i ≡ 1 [MOD p^u]) ∧
      atPoint ι ζ f a b ≠ 0 ∧ v (atPoint ι ζ f a b) ≤ (B : ℝ) / Nat.totient (p^m) :=
  ⟨centre_facts, torsion_of_mod_p_test p m u e d B ρ ι ζ he (cyclotomic_parameter hm hζ hp)
    hint hunit hker test level f hd⟩

end Summary

end Proofs.RankOneTorsion.RT_A2
