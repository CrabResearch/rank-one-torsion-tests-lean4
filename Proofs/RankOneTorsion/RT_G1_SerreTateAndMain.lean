import Proofs.RankOneTorsion.RT_A1_FormalGroupDigitAndInterp
import Proofs.RankOneTorsion.RT_A2_TorsionAndPolyGalois

/-!
# Rank-one torsion tests and the split CM example

All dimensions in the formal tests count rows and columns *after* the
distinguished ones. The CM example has a 4 by 4 cross block in an 8 by 8
symmetric pairing. The global arithmetic and geometric inputs are explicit.
-/

noncomputable section

namespace Proofs.RankOneTorsion.RT_G1

open RT_A1 RT_A2
open scoped BigOperators

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

section Evaluation

variable {O K : Type*} [CommRing O] [NormedField K]
  {r s : ℕ} (ι : O →+* K) (ζ : K) (hint : ∀ c, ‖ι c‖ ≤ 1) (hζ : ‖ζ - 1‖ < 1)
  (a : Fin r → ℕ) (b : Fin s → ℕ)

include hint hζ in
private theorem abs_converges (f : PowerSeries O) :
    Summable (fun n ↦ ‖ι (PowerSeries.coeff n f) * (ζ - 1)^n‖) := by
  apply Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _)
    _ (summable_geometric_of_lt_one (norm_nonneg _) hζ)
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (hint _)

private theorem arc_ok (R : Type*) [CommRing R] :
    MvPowerSeries.HasSubst (RT_A2.arc R a b) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (fun i ↦ by simp [RT_A2.arc])

theorem atPoint_C (c : O) : atPoint ι ζ (MvPowerSeries.C c) a b = ι c := by
  unfold atPoint
  rw [MvPowerSeries.subst_C]
  change (∑' n, ι (PowerSeries.coeff n (PowerSeries.C c)) * (ζ - 1)^n) = _
  rw [tsum_eq_single 0 (fun n hn ↦ by simp [PowerSeries.coeff_C, hn])]
  simp [PowerSeries.coeff_C]

/-- Cauchy multiplication after substitution. Absolute summability follows
from integrality alone, even for series with a nonzero constant term. -/
def atPointHom [CompleteSpace K] (hint : ∀ c, ‖ι c‖ ≤ 1) (hζ : ‖ζ - 1‖ < 1)
    (a : Fin r → ℕ) (b : Fin s → ℕ) :
    MvPowerSeries (Fin r × Fin s) O →+* K where
  toFun f := atPoint ι ζ f a b
  map_zero' := by simpa using atPoint_C ι ζ a b 0
  map_one' := by simpa using atPoint_C ι ζ a b 1
  map_add' f g := by
    let S : MvPowerSeries (Fin r × Fin s) O →ₐ[O] PowerSeries O :=
      MvPowerSeries.substAlgHom (arc_ok a b O)
    have he (F : MvPowerSeries (Fin r × Fin s) O) :
        atPoint ι ζ F a b = ∑' n, ι (PowerSeries.coeff n (S F)) * (ζ - 1)^n := by
      simp only [atPoint, S, MvPowerSeries.substAlgHom_apply]
    rw [he, he, he, map_add, ← (abs_converges ι ζ hint hζ (S f)).of_norm.tsum_add
      (abs_converges ι ζ hint hζ (S g)).of_norm]
    exact tsum_congr fun n ↦ by rw [map_add, map_add, add_mul]
  map_mul' f g := by
    let S : MvPowerSeries (Fin r × Fin s) O →ₐ[O] PowerSeries O :=
      MvPowerSeries.substAlgHom (arc_ok a b O)
    have he (F : MvPowerSeries (Fin r × Fin s) O) :
        atPoint ι ζ F a b = ∑' n, ι (PowerSeries.coeff n (S F)) * (ζ - 1)^n := by
      simp only [atPoint, S, MvPowerSeries.substAlgHom_apply]
    rw [he, he, he, map_mul, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (abs_converges ι ζ hint hζ (S f)) (abs_converges ι ζ hint hζ (S g))]
    apply tsum_congr
    intro n
    rw [PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have h : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [map_mul, ← h, pow_add]
    ring

variable [CompleteSpace K]
include hint hζ
theorem atPoint_zero : atPoint ι ζ 0 a b = 0 := map_zero (atPointHom ι ζ hint hζ a b)

theorem atPoint_one : atPoint ι ζ 1 a b = 1 := map_one (atPointHom ι ζ hint hζ a b)

theorem atPoint_add (f g : MvPowerSeries (Fin r × Fin s) O) :
    atPoint ι ζ (f + g) a b = atPoint ι ζ f a b + atPoint ι ζ g a b :=
  map_add (atPointHom ι ζ hint hζ a b) f g

theorem atPoint_mul (f g : MvPowerSeries (Fin r × Fin s) O) :
    atPoint ι ζ (f * g) a b = atPoint ι ζ f a b * atPoint ι ζ g a b :=
  map_mul (atPointHom ι ζ hint hζ a b) f g

theorem atPoint_pow (f : MvPowerSeries (Fin r × Fin s) O) (n : ℕ) :
    atPoint ι ζ (f ^ n) a b = atPoint ι ζ f a b ^ n :=
  map_pow (atPointHom ι ζ hint hζ a b) f n

theorem atPoint_aeval {σ : Type*} (z : σ → MvPowerSeries (Fin r × Fin s) O)
    (P : MvPolynomial σ O) :
    atPoint ι ζ (MvPolynomial.aeval z P) a b =
      MvPolynomial.eval₂ ι (fun i ↦ atPoint ι ζ (z i) a b) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval₂_C]
    exact atPoint_C ι ζ a b c
  | add p q hp hq =>
    rw [map_add, atPoint_add ι ζ hint hζ, hp, hq, MvPolynomial.eval₂_add]
  | mul_X p i hp =>
    rw [map_mul, atPoint_mul ι ζ hint hζ, hp, MvPolynomial.aeval_X,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]

end Evaluation

section FormalTest

/-- `r,s` count the unnormalized entries in each vector. -/
def budget (p : ℕ) [Fact p.Prime] (r s N : ℕ) : ℕ :=
  S p (bound p (r+1) (depth p s N))

theorem mod_p_test (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (r s N : ℕ) :
    ModPTest k (r+1) (s+1) N (budget p r s N) := by
  intro F hF
  obtain ⟨a, b, _, ha, hb, _, _, h⟩ := rt_a1_main p hF
  refine ⟨a, b, ha, hb, _, ENat.toNat_le_of_le_natCast h, ?_⟩
  exact (ENat.natCast_toNat (ne_top_of_le_ne_top (by simp) h)).symm

open Real in
def growthConstant (p r t : ℕ) : ℝ :=
  (1 / log 2 + 1 / log p) * (r * (p : ℝ)) *
    (log (2 + r * (p : ℝ)) / log 2 + beta p (t+1))

structure Theorem11 : Prop where
  test : ∀ {k : Type} [Field k] {r s : ℕ} (p : ℕ) [Fact p.Prime] [CharP k p]
    {F : MvPowerSeries (Fin (r+1) × Fin (s+1)) k} {d : ℕ}, F.order ≤ d →
    let h := depth p s d
    let D := (r+1) * (p^h-1)
    ∃ (a : Fin (r+1) → ℕ) (b : Fin (s+1) → ℕ) (w : Fin h → Option (Fin s)),
      a 0 = 1 ∧ b 0 = 1 ∧ (∑ i : Fin r, a i.succ) ≤ D ∧
      (∀ j : Fin s, b j.succ = digits p h w j) ∧ (matrixArc a b F).order ≤ ↑(S p D)
  size : ∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] (D h : ℕ),
    Fintype.card ((Fin h → Option J) × Simplex I D) =
      (Fintype.card J + 1)^h * (D + Fintype.card I).choose (Fintype.card I)
  growth : ∀ (p : ℕ) [Fact p.Prime] (r s : ℕ) {d : ℕ}, 1 ≤ d →
    (budget p r s d : ℝ) ≤ growthConstant p (r+1) s *
      ((d : ℝ) ^ beta p (s+1) * Real.log (2+d))
  exponent : 9.300 < beta 11 4 ∧ beta 11 4 < 9.301
  worst : ∀ (p : ℕ) [Fact p.Prime] {k I J : Type} [Field k] [CharP k p]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {d : ℕ}, 1 ≤ d →
    let m := (Fintype.card I+1)*(Fintype.card J+1)
    let q := Fintype.card I + Fintype.card J + 1
    ∃ (Q : MvPolynomial (Grid (Option I) J) k) (l : ℕ),
      (Q : MvPowerSeries (Grid (Option I) J) k).order = d ∧
      (d:ℝ)^((m:ℝ)/q) ≤ ((m.factorial : ℝ)^((q:ℝ)⁻¹) * p) * (p^l : ℕ) ∧
      ∀ (a : I → ℕ) (b : J → ℕ), ↑(p^l : ℕ) ≤
        (RT_A1.arc a b (Q : MvPowerSeries (Grid (Option I) J) k)).order

theorem paperO_theorem_1_1 : Theorem11 where
  test := @rt_a1_main
  size := list_size
  growth p _ r s _ hd := test_growth p (r+1) s hd
  exponent := beta_4_11_explicit
  worst := @worst_order

end FormalTest

section Torsion

/-- The fixed local inputs. The normalization is v(p) = 1. -/
structure LocalData (O k K : Type) [CommRing O] [Field k] [NormedField K] (p e : ℕ) where
  ρ : O →+* k
  ι : O →+* K
  he : 0 < e
  hp : ‖(p : K)‖ = Real.exp (-1)
  integral : ∀ c, ‖ι c‖ ≤ 1
  unit : ∀ c, ρ c ≠ 0 → ‖ι c‖ = 1
  ker : ∀ c, ρ c = 0 → ‖ι c‖ ≤ Real.exp (-(1 / (e : ℝ)))

abbrev Box (r s : ℕ) := Fin (r+1) × Fin (s+1)
abbrev Chart (O : Type) [CommRing O] (r s : ℕ) := Box r s → MvPowerSeries (Box r s) O

def Directions {r s : ℕ} (p u : ℕ) (a : Fin (r+1) → ℕ) (b : Fin (s+1) → ℕ) : Prop :=
  a 0 = 1 ∧ b 0 = 1 ∧ (∀ i, a i ≡ 1 [MOD p^u]) ∧ (∀ j, b j ≡ 1 [MOD p^u])

def SmallValue {K : Type} [NormedField K] (B q : ℕ) (x : K) : Prop :=
  x ≠ 0 ∧ v x ≤ (B : ℝ) / Nat.totient q

def Hit {K : Type} [NormedField K] {r s : ℕ} (p u m B : ℕ)
    (f : (Fin (r+1) → ℕ) → (Fin (s+1) → ℕ) → K) : Prop :=
  ∃ a b, Directions p u a b ∧ SmallValue B (p^m) (f a b)

variable {O k K : Type} [CommRing O] [Field k] [NormedField K]
  {p m u e r s d : ℕ} [Fact p.Prime]

def chartPoint (ι : O →+* K) (ζ : K) (z : Chart O r s)
    (a : Fin (r+1) → ℕ) (b : Fin (s+1) → ℕ) : Box r s → K :=
  fun i ↦ atPoint ι ζ (z i) a b

def GoodChart (ρ : O →+* k) (z : Chart O r s) : Prop :=
  InvertibleLinearPart (fun i ↦ MvPowerSeries.map ρ (z i))

def levelBudget (p : ℕ) [Fact p.Prime] (r s u d : ℕ) : ℕ := budget p r s (p^(2*u) * d)

variable [CompleteSpace K] [IsUltrametricDist K] [CharP k p]
  (D : LocalData O k K p e) {ζ : K} (hm : 0 < m) (hζ : IsPrimitiveRoot ζ (p^m))
  (level : e * levelBudget p r s u d < Nat.totient (p^m))

include hm hζ level in
theorem torsion_series (f : MvPowerSeries (Box r s) O) (hd : (f.map D.ρ).order ≤ d) :
    Hit p u m (levelBudget p r s u d) (atPoint D.ι ζ f) := by
  obtain ⟨a,b,ha,hb,ha',hb',h⟩ := (rt_a2_main p m u e d _ D.ρ D.ι ζ hm D.he hζ D.hp
    D.integral D.unit D.ker (mod_p_test k p r s _) level f hd).2
  exact ⟨a,b,⟨ha,hb,ha',hb'⟩,h⟩

include hm hζ level in
theorem torsion_integral (z : Chart O r s) (hz : GoodChart D.ρ z)
    (P : MvPolynomial (Box r s) O) (hP : P.map D.ρ ≠ 0) (hd : P.totalDegree ≤ d) :
    Hit p u m (levelBudget p r s u d)
      (fun a b ↦ MvPolynomial.eval₂ D.ι (chartPoint D.ι ζ z a b) P) := by
  have ht := cyclotomic_parameter hm hζ D.hp
  have hsmall : ‖ζ - 1‖ < 1 := by
    have hφ := Nat.totient_pos.mpr (pow_pos (Fact.out : Nat.Prime p).pos m)
    rw [ht, Real.exp_lt_one_iff]
    exact neg_neg_of_pos (by positivity)
  obtain ⟨a,b,ha,hb,ha',hb',h⟩ := torsion_coordinates p m u e d _ D.ρ D.ι ζ D.he ht
    D.integral D.unit D.ker (mod_p_test k p r s _) level z hz P hP hd
  rw [atPoint_aeval D.ι ζ D.integral hsmall] at h
  exact ⟨a,b,⟨ha,hb,ha',hb'⟩,h⟩

variable [IsDomain O] [ValuationRing O] {L : Type} [Field L] [Algebra O L] [IsFractionRing O L]

def PrimitiveScale (ρ : O →+* k) {σ : Type} (P : MvPolynomial σ L) (c : L) : Prop :=
  ∃ Q : MvPolynomial σ O, Q.map (algebraMap O L) = c • P ∧ Q.map ρ ≠ 0 ∧
    Q.totalDegree ≤ P.totalDegree

include hm hζ level in
/-- The bound for a polynomial over the fraction field applies after scaling
by a single scalar independent of the point. Nonvanishing descends without it. -/
theorem torsion_fraction (j : L →+* K) (hj : j.comp (algebraMap O L) = D.ι)
    (z : Chart O r s) (hz : GoodChart D.ρ z)
    (P : MvPolynomial (Box r s) L) (hP : P ≠ 0) (hd : P.totalDegree ≤ d) :
    ∃ (c : L) (a : Fin (r+1) → ℕ) (b : Fin (s+1) → ℕ), c ≠ 0 ∧ PrimitiveScale D.ρ P c ∧ Directions p u a b ∧
      let y := MvPolynomial.eval₂ j (chartPoint D.ι ζ z a b) P
      y ≠ 0 ∧ SmallValue (levelBudget p r s u d) (p^m) (j c * y) := by
  obtain ⟨c,Q,hc,hQ,hred,hdeg⟩ := primitive_normalization D.ρ P hP
  obtain ⟨a,b,hab,h⟩ := torsion_integral D hm hζ level z hz Q hred (hdeg.trans hd)
  refine ⟨c,a,b,hc,⟨Q,hQ,hred,hdeg⟩,hab,?_⟩
  have heq (x : Box r s → K) :
      MvPolynomial.eval₂ D.ι x Q = j c * MvPolynomial.eval₂ j x P := by
    rw [← hj, ← MvPolynomial.eval₂_map, hQ, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
  dsimp only at h
  rw [heq] at h
  exact ⟨right_ne_zero_of_mul h.1,h⟩

end Torsion

structure Theorem41 : Prop where
  series : ∀ {O k K : Type} [CommRing O] [Field k] [NormedField K]
    {p m u e r s d : ℕ} [Fact p.Prime] [CompleteSpace K] [IsUltrametricDist K] [CharP k p]
    (D : LocalData O k K p e) {ζ : K}, 0 < m → IsPrimitiveRoot ζ (p^m) →
    e * levelBudget p r s u d < Nat.totient (p^m) →
    ∀ f : MvPowerSeries (Box r s) O, (f.map D.ρ).order ≤ d →
    Hit p u m (levelBudget p r s u d) (atPoint D.ι ζ f)
  integral : ∀ {O k K : Type} [CommRing O] [Field k] [NormedField K]
    {p m u e r s d : ℕ} [Fact p.Prime] [CompleteSpace K] [IsUltrametricDist K] [CharP k p]
    (D : LocalData O k K p e) {ζ : K}, 0 < m → IsPrimitiveRoot ζ (p^m) →
    e * levelBudget p r s u d < Nat.totient (p^m) →
    ∀ z : Chart O r s, GoodChart D.ρ z → ∀ P : MvPolynomial (Box r s) O,
    P.map D.ρ ≠ 0 → P.totalDegree ≤ d →
    Hit p u m (levelBudget p r s u d)
      (fun a b ↦ MvPolynomial.eval₂ D.ι (chartPoint D.ι ζ z a b) P)
  fraction : ∀ {O k K : Type} [CommRing O] [Field k] [NormedField K]
    {p m u e r s d : ℕ} [Fact p.Prime] [CompleteSpace K] [IsUltrametricDist K] [CharP k p]
    (D : LocalData O k K p e) {ζ : K}, 0 < m → IsPrimitiveRoot ζ (p^m) →
    e * levelBudget p r s u d < Nat.totient (p^m) →
    ∀ [IsDomain O] [ValuationRing O] {L : Type} [Field L] [Algebra O L] [IsFractionRing O L]
    (j : L →+* K), j.comp (algebraMap O L) = D.ι →
    ∀ z : Chart O r s, GoodChart D.ρ z → ∀ P : MvPolynomial (Box r s) L,
    P ≠ 0 → P.totalDegree ≤ d →
    ∃ (c : L) (a : Fin (r+1) → ℕ) (b : Fin (s+1) → ℕ), c ≠ 0 ∧ PrimitiveScale D.ρ P c ∧ Directions p u a b ∧
      let y := MvPolynomial.eval₂ j (chartPoint D.ι ζ z a b) P
      y ≠ 0 ∧ SmallValue (levelBudget p r s u d) (p^m) (j c * y)

theorem paperO_theorem_4_1 : Theorem41 where
  series := @torsion_series
  integral := @torsion_integral
  fraction := @torsion_fraction

section Pairing

open Matrix

abbrev Half := Fin 4
abbrev Eight := Half ⊕ Half
abbrev Cross := Half × Half

theorem dimensions :
    Fintype.card Eight = 8 ∧ Fintype.card Cross = 16 ∧
    theta 11 4 = 34/44 ∧ beta 11 4 = Real.log 11 / Real.log (44/34) := by
  refine ⟨by simp [Eight, Half], by simp [Cross, Half], theta_4_11, ?_⟩
  rw [beta, theta_4_11, show (1:ℝ) / (34/44) = 44/34 by norm_num]
  norm_num

def Q {R : Type*} [Mul R] (a b : Half → R) (ij : Cross) : R := a ij.1 * b ij.2

theorem rank_one {R : Type*} [CommMonoid R] (a b : Half → R) (i j k l : Half) :
    Q a b (i,j) * Q a b (k,l) = Q a b (i,l) * Q a b (k,j) := by
  simp only [Q]
  ac_rfl

def symmetricBlock {R : Type*} [Zero R] (B : Cross → R) : Matrix Eight Eight R :=
  Matrix.of fun i j ↦ match i, j with
    | .inl x, .inr y => B (x,y)
    | .inr y, .inl x => B (x,y)
    | _, _ => 0

theorem block_symm {R : Type*} [Zero R] (B : Cross → R) : (symmetricBlock B).IsSymm := by
  apply Matrix.IsSymm.ext
  rintro (i|i) (j|j) <;> rfl

/-- The pairing is bilinear in the two étale vectors. -/
def pairing {R : Type*} [CommRing R] (B : Cross → R) (x y : Eight → R) :=
  x ⬝ᵥ (symmetricBlock B *ᵥ y)

theorem pairing_symmetric {R : Type*} [CommRing R] (B : Cross → R) (x y : Eight → R) :
    pairing B x y = pairing B y x := by
  unfold pairing
  rw [dotProduct_mulVec, ← mulVec_transpose, (block_symm B).eq, dotProduct_comm]

theorem pairing_bilinear {R : Type*} [CommRing R] (B : Cross → R) (x y z : Eight → R) (c : R) :
    pairing B (x + c • y) z = pairing B x z + c * pairing B y z ∧
    pairing B z (x + c • y) = pairing B z x + c * pairing B z y := by
  have h : pairing B (x + c • y) z = pairing B x z + c * pairing B y z := by
    rw [pairing, add_dotProduct, smul_dotProduct, smul_eq_mul]
    rfl
  exact ⟨h, by rw [pairing_symmetric B z, h, pairing_symmetric B x, pairing_symmetric B y]⟩

variable {q : ℕ}

def reduceQ (q : ℕ) : ZMod (q^2) →+* ZMod q :=
  ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) _

/-- With compatible roots at levels q² and q, multiplication by q is
reduction of the exponent. This homomorphism computes qx − α(y). -/
def obstruction (B : Cross → ZMod q) :
    ((Eight → ZMod (q^2)) × (Eight → ZMod q)) →+ (Eight → ZMod q) where
  toFun xy := (reduceQ q ∘ xy.1) - symmetricBlock B *ᵥ xy.2
  map_zero' := by ext; simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, mulVec_add]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, map_add]
    abel

def Hα (B : Cross → ZMod q) := (obstruction B).ker

theorem mem_Hα (B : Cross → ZMod q) (x : Eight → ZMod (q^2)) (y : Eight → ZMod q) :
    (x,y) ∈ Hα B ↔ reduceQ q ∘ x = symmetricBlock B *ᵥ y :=
  sub_eq_zero

theorem obstruction_zero_left (B : Cross → ZMod q) (y : Eight → ZMod q) :
    obstruction B (0,y) = -(symmetricBlock B *ᵥ y) := by
  change (reduceQ q ∘ (0 : Eight → ZMod (q^2))) - _ = _
  ext i
  simp

/-- Subtracting a lift in the kernel gives the negative sign independently
of the lift chosen, as in the Serre–Tate lifting formula. -/
theorem lift_sign (B : Cross → ZMod q) {w : Eight → ZMod (q^2)} {y : Eight → ZMod q}
    (hw : (w,y) ∈ Hα B) : reduceQ q ∘ (-w) = obstruction B (0,y) := by
  rw [obstruction_zero_left, ← (mem_Hα B w y).mp hw]
  ext i
  simp

theorem cross_obstruction (B : Cross → ZMod q) (i j : Half) :
    obstruction B (0, Pi.single (.inr j) 1) (.inl i) = -B (i,j) := by
  rw [obstruction_zero_left, mulVec_single_one]
  rfl

variable [NeZero q]

theorem Hα_order (B : Cross → ZMod q) : Nat.card (Hα B) = q^16 := by
  have hs : Function.Surjective (obstruction B) := by
    intro y
    refine ⟨(fun i ↦ ((y i).val : ZMod (q^2)), 0), ?_⟩
    change (reduceQ q ∘ _) - (symmetricBlock B *ᵥ (0 : Eight → ZMod q)) = _
    rw [mulVec_zero, sub_zero]
    ext i
    simp only [Function.comp_apply, map_natCast, ZMod.natCast_zmod_val]
  have h := (obstruction B).ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ hs).toEquiv] at h
  have h8 : Nat.card Eight = 8 := by rw [Nat.card_eq_fintype_card]; exact dimensions.1
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_zmod, h8] at h
  apply Nat.eq_of_mul_eq_mul_left (show 0 < q^8 from pow_pos (NeZero.pos q) _)
  unfold Hα
  rw [← h]
  ring

private theorem kill_reduced {x : ZMod (q^2)} (h : reduceQ q x = 0) :
    (q : ZMod (q^2)) * x = 0 := by
  have hv : (x.val : ZMod q) = 0 := by rw [← map_natCast (reduceQ q), ZMod.natCast_zmod_val, h]
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hv
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  simpa only [pow_two] using Nat.mul_dvd_mul_left q hd

/-- Isotropy in the actual q²-torsion pairing, for arbitrary lifts η, η'. -/
theorem Hα_isotropic (B : Cross → ZMod q) (x x' η η' : Eight → ZMod (q^2))
    (h : (x, reduceQ q ∘ η) ∈ Hα B) (h' : (x', reduceQ q ∘ η') ∈ Hα B) :
    (q : ZMod (q^2)) * (x ⬝ᵥ η' - η ⬝ᵥ x') = 0 := by
  apply kill_reduced
  rw [map_sub, RingHom.map_dotProduct, RingHom.map_dotProduct, (mem_Hα _ _ _).mp h, (mem_Hα _ _ _).mp h', sub_eq_zero,
    dotProduct_comm]
  exact pairing_symmetric B _ _

end Pairing

section SerreTate

variable {K : Type} [NormedField K] {q : ℕ} [NeZero q] {ζ : K}

def residueBlock (q : ℕ) (a b : Half → ℕ) : Cross → ZMod q := fun ij ↦ ↑(Q a b ij)

/-- Character of the obstruction to lifting an étale basis vector. -/
def ST (ζ : K) (B : Cross → ZMod q) (ij : Cross) : K :=
  ζ ^ (obstruction B (0, Pi.single (.inr ij.2) 1) (.inl ij.1)).val - 1

theorem ST_injective (hζ : IsPrimitiveRoot ζ q) :
    Function.Injective (ST (q := q) ζ) := by
  intro B B' h
  funext ij
  have he := congrFun h ij
  simp only [ST, cross_obstruction, sub_left_inj] at he
  exact neg_injective ((ZMod.val_injective q) (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) he))

theorem ST_formula (hζ : IsPrimitiveRoot ζ q) (a b : Half → ℕ) (ij : Cross) :
    ST ζ (residueBlock q a b) ij = ζ ^ (-((Q a b ij : ℕ) : ℤ)) - 1 := by
  have hpow (n : ℕ) : ζ ^ (n % q) = ζ ^ n := by
    rw [hζ.eq_orderOf, pow_mod_orderOf]
  have hneg (x : ZMod q) : ζ ^ (-x).val = (ζ ^ x.val)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, ← hpow, ← ZMod.val_add, neg_add_cancel, ZMod.val_zero, pow_zero]
  rw [ST, cross_obstruction, hneg, residueBlock, ZMod.val_natCast, hpow, zpow_neg, zpow_natCast]

theorem ST_atPoint {O : Type} [CommRing O] (ι : O →+* K)
    (hζ : IsPrimitiveRoot ζ q) (a b : Half → ℕ) (ij : Cross) :
    atPoint ι ζ⁻¹ (MvPowerSeries.X ij) a b = ST ζ (residueBlock q a b) ij := by
  rw [atPoint_X, ST_formula hζ, zpow_neg, zpow_natCast, inv_pow, Q]

/-- Both the change of directions and the sign convention agree on the
actual evaluation map. -/
theorem ST_tensor {O : Type} [CommRing O] (ι : O →+* K)
    (hζ : IsPrimitiveRoot ζ q) (p u : ℕ) (a b : Half → ℕ) (ha : a 0 = 1) (hb : b 0 = 1) :
    let A := liftDirection (p^u) a
    let B := liftDirection (p^u) b
    Directions p u A B ∧
    (∀ f : MvPowerSeries Cross O, atPoint ι ζ⁻¹ (tensor p u f) a b = atPoint ι ζ⁻¹ f A B) ∧
    ∀ ij : Cross, atPoint ι ζ⁻¹ (tensor p u (MvPowerSeries.X ij)) a b =
      ST ζ (residueBlock q A B) ij := by
  have hA := lift_direction_congr ha (p^u)
  have hB := lift_direction_congr hb (p^u)
  have ht (f : MvPowerSeries Cross O) : atPoint ι ζ⁻¹ (tensor p u f) a b =
      atPoint ι ζ⁻¹ f (liftDirection (p^u) a) (liftDirection (p^u) b) := by
    simp only [atPoint, tensor_arc]
  exact ⟨⟨hA.1,hB.1,hA.2,hB.2⟩,ht,fun ij ↦ (ht _).trans (ST_atPoint ι hζ _ _ ij)⟩

end SerreTate

section Centre

open Polynomial

theorem real_split : ((g ℚ).map (algebraMap ℚ ℝ)).Splits := by
  obtain ⟨x,_,_,hx⟩ := centre_facts.realRoots
  rw [g_map, hx]
  exact Splits.prod (fun _ _ ↦ Splits.X_sub_C _)

/-- Disjointness in quadratic form: adjoining √−7 still has degree two
over the entire splitting field of g. -/
theorem quadratic_disjoint :
    Irreducible (X^2 - C (-7) : Polynomial (g ℚ).SplittingField) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_X_pow_sub_C]
    decide
  intro x hx
  let f := SplittingField.lift (g ℚ) real_split
  have he : (f x)^2 = (-7 : ℝ) := by
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
    rw [← map_pow, hx, map_neg, map_ofNat]
  nlinarith [sq_nonneg (f x)]

local instance : Fact (((g ℚ).map (algebraMap ℚ ℝ)).Splits) := ⟨real_split⟩

def rootNumbering : (g ℚ).rootSet ℝ ≃ Fin 8 :=
  Fintype.equivFinOfCardEq ((card_rootSet_eq_natDegree centre_facts.rational.separable
    real_split).trans (g_degree ℚ))

def rootAction : (g ℚ).Gal →* Equiv.Perm (Fin 8) :=
  rootNumbering.permCongrHom.toMonoidHom.comp (Gal.galActionHom (g ℚ) ℝ)

/-- Precisely the external Frobenius step. Fixed points are omitted in
Mathlib's cycle type. No permutation witnesses are assumed separately. -/
def Dedekind : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (L : List (Polynomial (ZMod ℓ))),
    Squarefree (g (ZMod ℓ)) → g (ZMod ℓ) = L.prod → (∀ f ∈ L, Irreducible f) →
    ∃ σ ∈ rootAction.range, σ.cycleType =
      (↑((L.map natDegree).filter (fun d ↦ 1 < d)) : Multiset ℕ)

theorem full_galois_group (hd : Dedekind) :
    Nonempty ((g ℚ).Gal ≃* Equiv.Perm (Fin 8)) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let : Fact (Nat.Prime 53) := ⟨by decide⟩
  have H := centre_facts
  obtain ⟨h5,h19,h53,_⟩ := H.squarefree
  obtain ⟨a,ma,ha⟩ := hd 5 [g (ZMod 5)] h5 (by simp) (by simpa using H.mod5.1)
  obtain ⟨e19,i1,i7,d1,d7⟩ := H.mod19
  obtain ⟨b,mb,hb⟩ := hd 19 [X - 8, f19] h19 (by simpa using e19)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro f (rfl|rfl) <;> assumption)
  obtain ⟨e53,i2,i3,i3',d2,d3,d3'⟩ := H.mod53
  obtain ⟨c,mc,hc⟩ := hd 53 [q53,r53,s53] h53 (by simpa [mul_assoc] using e53)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro f (rfl|rfl|rfl) <;> assumption)
  have ht := H.cycles rootAction.range ma mb mc
    (by simpa [H.mod5.2] using ha) (by simpa [d1,d7] using hb) (by simp [d2,d3,d3'] at hc; exact hc)
  exact ⟨MulEquiv.ofBijective rootAction
    ⟨rootNumbering.permCongrHom.injective.comp (Gal.galActionHom_injective (g ℚ) ℝ),
      MonoidHom.range_eq_top.mp ht⟩⟩

end Centre

section SplitPairing

open Matrix

/-- The two idempotents act by c, d on the étale part and in the opposite
order after duality. -/
def splitFactors {R : Type*} (c d : R) : Eight → R := Sum.elim (fun _ ↦ c) (fun _ ↦ d)

theorem split_compatibility {R : Type*} [CommRing R] (c d : R) (B : Cross → R) :
    diagonal (splitFactors d c) * symmetricBlock B =
      symmetricBlock B * diagonal (splitFactors c d) := by
  ext i j
  rw [diagonal_mul, mul_diagonal]
  rcases i with i|i <;> rcases j with j|j <;> simp [splitFactors, symmetricBlock, mul_comm]

theorem pairing_conjugation {R : Type*} [CommRing R] (B : Cross → R) (c d : R) (x y : Eight → R) :
    pairing B (diagonal (splitFactors c d) *ᵥ x) y =
      pairing B x (diagonal (splitFactors d c) *ᵥ y) := by
  unfold pairing
  rw [mulVec_mulVec, ← split_compatibility, ← mulVec_mulVec, dotProduct_mulVec x,
    ← mulVec_transpose, diagonal_transpose]

variable {q : ℕ}

theorem Hα_stable (B : Cross → ZMod q) (c d : ZMod (q^2))
    {x : Eight → ZMod (q^2)} {y : Eight → ZMod q} (h : (x,y) ∈ Hα B) :
    (diagonal (splitFactors d c) *ᵥ x,
     diagonal (splitFactors (reduceQ q c) (reduceQ q d)) *ᵥ y) ∈ Hα B := by
  rw [mem_Hα, mulVec_mulVec, ← split_compatibility, ← mulVec_mulVec, ← (mem_Hα _ _ _).mp h]
  funext i
  rcases i with i|i <;> simp [mulVec_diagonal, splitFactors]

variable {K : Type} [NormedField K] [NeZero q] {ζ : K}

/-- Multiplicative form of the signed pairing in the quotient. -/
def characterPair (ζ : K) (B : Cross → ZMod q) (x y : Eight → ZMod q) : K :=
  ζ ^ (-pairing B x y).val

theorem character_pairing (hζ : IsPrimitiveRoot ζ q) (B : Cross → ZMod q)
    (x y z : Eight → ZMod q) :
    characterPair ζ B x y = characterPair ζ B y x ∧
    characterPair ζ B (x + y) z = characterPair ζ B x z * characterPair ζ B y z ∧
    characterPair ζ B z (x + y) = characterPair ζ B z x * characterPair ζ B z y := by
  have hmul (a b : ZMod q) : ζ ^ (a+b).val = ζ ^ a.val * ζ ^ b.val := by
    rw [ZMod.val_add, ← pow_add]
    have hn (n : ℕ) : ζ ^ (n % q) = ζ ^ n := by rw [hζ.eq_orderOf, pow_mod_orderOf]
    exact hn _
  have h : characterPair ζ B (x+y) z = characterPair ζ B x z * characterPair ζ B y z := by
    have ha : pairing B (x+y) z = pairing B x z + pairing B y z := by
      simpa using (pairing_bilinear B x y z 1).1
    simp only [characterPair, ha, neg_add, hmul]
  refine ⟨by rw [characterPair, characterPair, pairing_symmetric], h, ?_⟩
  simpa only [characterPair, pairing_symmetric B z] using h

omit [NeZero q] in
theorem character_cross (ζ : K) (B : Cross → ZMod q) (i j : Half) :
    characterPair ζ B (Pi.single (.inl i) 1) (Pi.single (.inr j) 1) - 1 = ST ζ B (i,j) := by
  rw [characterPair, pairing, single_dotProduct, one_mul, mulVec_single_one, ST, cross_obstruction]
  rfl

end SplitPairing

section Torus

abbrev Units11 := ℤ_[11]ˣ
/-- Coordinates are t, w and the cyclotomic multiplier χ. The two étale
actions are t and w⁻¹. -/
abbrev Weights := (Half → Units11) × (Half → Units11) × Units11

def InTorus (u : ℕ) (t w : Half → Units11) : Prop :=
  (∀ i, Principal u (t i) ∧ Principal u (w i)) ∧ (∏ i, t i * w i) = 1

def redUnit (m : ℕ) : Units11 →* (ZMod (11^m))ˣ :=
  Units.map (PadicInt.toZModPow (p := 11) m).toMonoidHom

theorem redUnit_one (u : ℕ) (a : Units11) : Principal u a ↔ redUnit u a = 1 := by
  rw [← Units.val_inj]
  rfl

/-- The principal congruence subgroup in the seven-dimensional torus,
with trivial cyclotomic multiplier. -/
def U (u : ℕ) : Subgroup Weights where
  carrier := {g | g.2.2 = 1 ∧ InTorus u g.1 g.2.1}
  one_mem' := by simp [InTorus, redUnit_one]
  mul_mem' := by
    rintro ⟨t,w,r⟩ ⟨t',w',r'⟩ ⟨hr,h,hp⟩ ⟨hr',h',hp'⟩
    change r * r' = 1 ∧ InTorus u (t*t') (w*w')
    refine ⟨by change r = 1 at hr; change r' = 1 at hr'; rw [hr,hr',one_mul], fun i ↦ ?_, ?_⟩
    · simp only [redUnit_one] at h h' ⊢
      simp [map_mul,(h i).1,(h i).2,(h' i).1,(h' i).2]
    · change (∏ i, t i * t' i * (w i * w' i)) = 1
      rw [show (fun i ↦ t i * t' i * (w i * w' i)) =
          fun i ↦ t i * w i * (t' i * w' i) by funext; ac_rfl, Finset.prod_mul_distrib]
      exact (congrArg₂ (· * ·) hp hp').trans (one_mul _)
  inv_mem' := by
    rintro ⟨t,w,r⟩ ⟨hr,h,hp⟩
    change r⁻¹ = 1 ∧ InTorus u t⁻¹ w⁻¹
    refine ⟨by change r = 1 at hr; rw [hr,inv_one], fun i ↦ ?_, ?_⟩
    · simp only [redUnit_one] at h ⊢
      simp [(h i).1,(h i).2]
    · change (∏ i, (t i)⁻¹ * (w i)⁻¹) = 1
      simp only [← mul_inv, Finset.prod_inv_distrib]
      exact (congrArg Inv.inv hp).trans inv_one

/-- The open-image input on the integral Tate representation. -/
def Lombardo {Γ : Type} [Group Γ] (ρ : Γ →* Weights) (u : ℕ) : Prop :=
  1 ≤ u ∧ U u ≤ ρ.range

def actedBlock (m : ℕ) (g : Weights) (ij : Cross) : ZMod (11^m) :=
  ↑(redUnit m (g.2.2 * (g.1 ij.1)⁻¹ * g.2.1 ij.2))

/-- Conjugation of the initial all-ones kernel. Duality inserts χ only once. -/
def dualFactors (g : Weights) : Eight → Units11 :=
  Sum.elim (fun i ↦ (g.1 i)⁻¹) g.2.1

theorem conjugate_block (m : ℕ) (g : Weights) :
    let d := fun i ↦ (redUnit m (dualFactors g i) : ZMod (11^m))
    let c := (redUnit m g.2.2 : ZMod (11^m))
    Matrix.diagonal (fun i ↦ c * d i) *
      symmetricBlock (fun _ ↦ (1 : ZMod (11^m))) * Matrix.diagonal d =
      symmetricBlock (actedBlock m g) := by
  dsimp only
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases i with i|i <;> rcases j with j|j <;>
    simp [symmetricBlock, dualFactors, actedBlock, map_mul, mul_assoc, mul_comm, mul_left_comm]

private theorem principalNat {n u : ℕ} (h : n ≡ 1 [MOD 11^u]) :
    Principal u (n : ℤ_[11]) := by
  rw [Principal, map_natCast]
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

private theorem unitNat {n u : ℕ} (hu : 1 ≤ u) (h : n ≡ 1 [MOD 11^u]) :
    IsUnit (n : ℤ_[11]) := by
  apply IsLocalRing.isUnit_of_mem_nonunits_one_sub_self
  rw [mem_nonunits_iff, PadicInt.not_isUnit_iff, norm_sub_rev]
  exact principal_small hu (principalNat h)

theorem realize_block {Γ : Type} [Group Γ] {ρ : Γ →* Weights} {u : ℕ}
    (ho : Lombardo ρ u) (m : ℕ) (a b : Half → ℕ)
    (ha : ∀ i, a i ≡ 1 [MOD 11^u]) (hb : ∀ j, b j ≡ 1 [MOD 11^u]) :
    ∃ γ : Γ, actedBlock m (ρ γ) = residueBlock (11^m) a b := by
  let A := fun i ↦ (unitNat ho.1 (ha i)).unit
  let B := fun j ↦ (unitNat ho.1 (hb j)).unit
  obtain ⟨l, _, _, htw, hprod, hmul⟩ := centre_facts.parameters ho.1 A B
    (fun i ↦ principalNat (ha i)) (fun j ↦ principalNat (hb j))
  obtain ⟨γ,hγ⟩ := ho.2 (show ((fun i ↦ l / A i), (fun j ↦ l * B j), 1) ∈ U u from
    ⟨rfl,htw,hprod⟩)
  refine ⟨γ, ?_⟩
  rw [hγ]
  funext ij
  simp only [actedBlock, one_mul, hmul]
  change PadicInt.toZModPow m ((a ij.1 : ℤ_[11]) * (b ij.2 : ℤ_[11])) =
    ((a ij.1 * b ij.2 : ℕ) : ZMod (11^m))
  rw [map_mul, map_natCast, map_natCast, Nat.cast_mul]

/-- Three free rows and four columns. The first column is free for
counting conjugates, and fixed only for the analytic test. -/
abbrev Params (R : Type) := (Fin 3 → R) × (Half → R)

theorem parameter_count (R : Type) [Fintype R] :
    Fintype.card (Params R) = (Fintype.card R)^7 := by
  simp only [Params, Half, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]

def encode (m : ℕ) (g : Weights) : Params (ZMod (11^m))ˣ :=
  (fun i ↦ redUnit m (g.1 0 * (g.1 i.succ)⁻¹), fun j ↦ redUnit m (g.2.2 * (g.1 0)⁻¹ * g.2.1 j))

def decode {q : ℕ} (t : Params (ZMod q)ˣ) (ij : Cross) : ZMod q :=
  ↑((Fin.cons (1 : (ZMod q)ˣ) t.1 : Half → (ZMod q)ˣ) ij.1 * t.2 ij.2)

theorem decode_encode (m : ℕ) (g : Weights) :
    decode (encode m g) = actedBlock m g := by
  funext ij
  obtain ⟨i,j⟩ := ij
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp [decode, encode, actedBlock]
  · simp only [decode, encode, Fin.cons_succ, actedBlock, ← map_mul]
    congr 2
    calc
      _ = (g.1 0 * (g.1 0)⁻¹) * (g.2.2 * (g.1 i.succ)⁻¹ * g.2.1 j) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel, one_mul]

def principalDigit (u : ℕ) {n : ℕ} (x : Fin n) := 1 + 11^u * x.val

theorem principalDigit_mod (u : ℕ) {n : ℕ} (x : Fin n) :
    principalDigit u x ≡ 1 [MOD 11^u] := by simp [principalDigit, Nat.ModEq]

theorem digit_inj {u m : ℕ} (hu : u ≤ m) :
    Function.Injective (fun x : Fin (11^(m-u)) ↦ (principalDigit u x : ZMod (11^m))) := by
  intro x y h
  have he := Nat.ModEq.add_left_cancel' 1 ((ZMod.natCast_eq_natCast_iff _ _ _).mp h)
  have eq : 11^u * 11^(m-u) = (11:ℕ)^m := by rw [mul_comm, Nat.pow_sub_mul_pow _ hu]
  rw [← eq] at he
  exact Fin.ext ((Nat.ModEq.mul_left_cancel' (by positivity) he).eq_of_lt_of_lt x.isLt y.isLt)

def rows (u : ℕ) {n : ℕ} (t : Params (Fin n)) : Half → ℕ := Fin.cons 1 (principalDigit u ∘ t.1)
def cols (u : ℕ) {n : ℕ} (t : Params (Fin n)) : Half → ℕ := principalDigit u ∘ t.2

theorem free_parameters {u m : ℕ} (hpos : 1 ≤ u) (h : u ≤ m) :
    Function.Injective (fun t : Params (Fin (11^(m-u))) ↦
      residueBlock (11^m) (rows u t) (cols u t)) := by
  intro x y he
  have hcol : x.2 = y.2 := by
    funext j
    apply digit_inj h
    simpa [residueBlock, Q, rows, cols] using congrFun he (0,j)
  refine Prod.ext ?_ hcol
  funext i
  apply digit_inj h
  have hu : IsUnit (principalDigit u (y.2 0) : ZMod (11^m)) := by
    simpa using (unitNat hpos (principalDigit_mod u (y.2 0))).map (PadicInt.toZModPow m)
  apply hu.mul_left_inj.mp
  simpa [residueBlock, Q, rows, cols, hcol] using congrFun he (i.succ,0)

end Torus

section Geometry

abbrev Absolute (F : Type) [Field F] := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F
abbrev Emb (F E : Type) [Field F] [Field E] [Algebra F E] := E →ₐ[F] AlgebraicClosure F

variable {F E O K : Type} [Field F] [Field E] [Algebra F E] [CommRing O] [NormedField K]
  [Algebra F K] {ι : O →+* K} {m u : ℕ} {ζ : K}

/-- Fixed data of the split eightfold, marking, completion and integral chart.
Only the algebraic values of the coordinates are acted on by Galois. -/
structure CMModel (F : Type) [Field F] [Algebra F K] (ι : O →+* K) where
  Point : Type
  A : Point
  IsCM : Point → Prop
  cm : IsCM A
  Isogenous : Point → Point → Prop
  cm_isogeny : ∀ x, IsCM A → Isogenous A x → IsCM x
  disc : Point → Prop
  st : Point → Cross → K
  z : Chart O 3 3
  coordinates : Point → Cross → K
  chart : ∀ x, disc x → ∀ (ξ : K) (a b : Half → ℕ),
    ‖ξ - 1‖ < 1 → st x = (fun ij : Cross ↦ atPoint ι ξ (MvPowerSeries.X ij) a b) →
    coordinates x = chartPoint ι ξ z a b
  place : AlgebraicClosure F →ₐ[F] K
  tate : Absolute F →* Weights

variable [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]

def conjugate (E : Type) [Field E] [Algebra F E] [Algebra E (AlgebraicClosure F)]
    [IsScalarTower F E (AlgebraicClosure F)] (γ : Absolute F) : Emb F E :=
  γ.toAlgHom.comp (IsScalarTower.toAlgHom F E (AlgebraicClosure F))

theorem conjugate_surjective : Function.Surjective (conjugate (F := F) E) := by
  intro σ
  let f := σ.liftNormal (AlgebraicClosure F)
  refine ⟨AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f), ?_⟩
  exact AlgHom.ext fun x ↦ σ.liftNormal_commutes (AlgebraicClosure F) x

def transported (m : ℕ) (g : Weights) (ij : Cross) : ZMod (11^m) :=
  let d := fun i ↦ (redUnit m (dualFactors g i) : ZMod (11^m))
  let c := (redUnit m g.2.2 : ZMod (11^m))
  (Matrix.diagonal (fun i ↦ c * d i) *
    symmetricBlock (fun _ ↦ (1 : ZMod (11^m))) * Matrix.diagonal d) (.inl ij.1) (.inr ij.2)

theorem transported_eq (m : ℕ) (g : Weights) : transported m g = actedBlock m g := by
  funext ij
  unfold transported
  dsimp only
  have h := conjugate_block m g
  dsimp only at h
  rw [h]
  rfl

open Matrix in
def Isotropic {q : ℕ} (B : Cross → ZMod q) : Prop :=
  ∀ x x' η η' : Eight → ZMod (q^2),
    (x, reduceQ q ∘ η) ∈ Hα B → (x', reduceQ q ∘ η') ∈ Hα B →
    (q : ZMod (q^2)) * (x ⬝ᵥ η' - η ⬝ᵥ x') = 0

/-- Geometric inputs at one level. E is the field of the marked point:
its embeddings label distinct conjugates. The quotient and Katz hypotheses
are only needed on the subgroups satisfying the two finite pairing checks.
The map on other subgroups can be extended arbitrarily. -/
structure CMLevel (X : CMModel F ι) (E : Type) [Field E] [Algebra F E]
    [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
    (m : ℕ) (ζ : K) where
  mark : Emb F E → X.Point
  faithful : Function.Injective mark
  value : Cross → E
  algebraic : ∀ σ, X.coordinates (mark σ) = fun i ↦ X.place (σ (value i))
  quotient : AddSubgroup ((Eight → ZMod ((11^m)^2)) × (Eight → ZMod (11^m))) → X.Point
  transport : ∀ γ : Absolute F,
    mark (conjugate E γ) = quotient (Hα (transported m (X.tate γ)))
  katz : ∀ B : Cross → ZMod (11^m), Nat.card (Hα B) = (11^m)^16 → Isotropic B →
    X.Isogenous X.A (quotient (Hα B)) ∧ X.disc (quotient (Hα B)) ∧
    X.st (quotient (Hα B)) = ST ζ B

variable {X : CMModel F ι} (Y : CMLevel X E m ζ)

theorem CMLevel.orbit (γ : Absolute F) :
    Y.mark (conjugate E γ) = Y.quotient (Hα (actedBlock m (X.tate γ))) := by
  rw [Y.transport, transported_eq]

theorem CMLevel.properties (γ : Absolute F) :
    let y := Y.mark (conjugate E γ)
    X.Isogenous X.A y ∧ X.IsCM y ∧ X.disc y ∧ X.st y = ST ζ (actedBlock m (X.tate γ)) := by
  dsimp only
  rw [Y.orbit]
  obtain ⟨hi,hdisc,hst⟩ := Y.katz (actedBlock m (X.tate γ)) (Hα_order _) (Hα_isotropic _)
  exact ⟨hi,X.cm_isogeny _ X.cm hi,hdisc,hst⟩

def CMLevel.y := Y.mark (conjugate E (1 : Absolute F))

theorem CMLevel.base :
    Y.y = Y.quotient (Hα (residueBlock (11^m) (fun _ ↦ 1) (fun _ ↦ 1))) ∧
    X.Isogenous X.A Y.y ∧ X.IsCM Y.y ∧ X.disc Y.y ∧
    X.coordinates Y.y = fun i ↦ X.place (algebraMap E (AlgebraicClosure F) (Y.value i)) := by
  have h := Y.properties 1
  refine ⟨?_,h.1,h.2.1,h.2.2.1,Y.algebraic _⟩
  rw [CMLevel.y, Y.orbit, map_one]
  have he : actedBlock m 1 = residueBlock (11^m) (fun _ ↦ 1) (fun _ ↦ 1) := by
    funext ij
    simp [actedBlock, residueBlock, Q]
  rw [he]

variable [FiniteDimensional F E] [Algebra.IsSeparable F E]

include Y in
theorem orbit_upper : Module.finrank F E ≤ (Nat.totient (11^m))^7 := by
  classical
  choose γ hγ using (conjugate_surjective (F := F) (E := E))
  let code := fun σ : Emb F E ↦ encode m (X.tate (γ σ))
  have injective : Function.Injective code := by
    intro σ τ he
    have h := congrArg decode he
    simp only [code, decode_encode] at h
    apply Y.faithful
    rw [← hγ σ, ← hγ τ, Y.orbit, Y.orbit, h]
  have h := Fintype.card_le_of_injective code injective
  rw [parameter_count, ZMod.card_units_eq_totient] at h
  rw [← AlgHom.card F E (AlgebraicClosure F)]
  exact h

include Y in
theorem orbit_lower (hζ : IsPrimitiveRoot ζ (11^m)) (ho : Lombardo X.tate u) :
    (11^(m-u))^7 ≤ Module.finrank F E := by
  classical
  rw [← AlgHom.card F E (AlgebraicClosure F)]
  by_cases hu : u ≤ m
  · let T := Params (Fin (11^(m-u)))
    have hs (t : T) : ∃ γ : Absolute F, actedBlock m (X.tate γ) =
        residueBlock (11^m) (rows u t) (cols u t) := by
      apply realize_block ho
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [rows, Nat.ModEq]
        · simpa [rows] using principalDigit_mod u (t.1 j)
      · exact fun j ↦ principalDigit_mod u (t.2 j)
    choose γ hγ using hs
    let f := fun t ↦ conjugate E (γ t)
    have hinj : Function.Injective f := by
      intro t t' he
      have hx := congrArg (fun σ ↦ X.st (Y.mark σ)) he
      change X.st (Y.mark (conjugate E (γ t))) = X.st (Y.mark (conjugate E (γ t'))) at hx
      rw [(Y.properties _).2.2.2, (Y.properties _).2.2.2, hγ, hγ] at hx
      exact free_parameters ho.1 hu (ST_injective hζ hx)
    have h := Fintype.card_le_of_injective f hinj
    change Fintype.card (Params _) ≤ _ at h
    rw [parameter_count, Fintype.card_fin] at h
    exact h
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero, one_pow]
    exact Fintype.card_pos_iff.mpr ⟨conjugate E (1 : Absolute F)⟩

end Geometry

section Equations

variable {F E O k K : Type} [Field F] [Field E] [Algebra F E] [CommRing O] [Field k]
  [NormedField K] [Algebra F K] [Algebra E (AlgebraicClosure F)]
  [IsScalarTower F E (AlgebraicClosure F)] {e m u : ℕ} {ζ : K}
  {D : LocalData O k K 11 e} {X : CMModel F D.ι} (Y : CMLevel X E m ζ)

/-- Transfer through algebraic embeddings before passing to the completion.
There is no assumption of an action by isometries on K. -/
theorem eval_conjugate (P : MvPolynomial Cross F) (σ : Emb F E) :
    MvPolynomial.aeval (X.coordinates (Y.mark σ)) P =
      X.place (σ (MvPolynomial.aeval Y.value P)) := by
  rw [Y.algebraic, MvPolynomial.aeval_def, MvPolynomial.aeval_def]
  let f := X.place.comp σ
  have h := MvPolynomial.hom_eval₂ P (algebraMap F E) f.toRingHom Y.value
  rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap] at h
  exact h.symm

variable [IsUltrametricDist K]

theorem chart_conjugate (hm : 0 < m) (hζ : IsPrimitiveRoot ζ (11^m)) (ho : Lombardo X.tate u)
    (a b : Half → ℕ) (ha : ∀ i, a i ≡ 1 [MOD 11^u]) (hb : ∀ j, b j ≡ 1 [MOD 11^u]) :
    ∃ γ : Absolute F, X.coordinates (Y.mark (conjugate E γ)) = chartPoint D.ι ζ⁻¹ X.z a b := by
  obtain ⟨γ,hγ⟩ := realize_block ho m a b ha hb
  obtain ⟨_,_,hd,hs⟩ := Y.properties γ
  refine ⟨γ, X.chart _ hd ζ⁻¹ a b ?_ ?_⟩
  · have hφ := Nat.totient_pos.mpr (show 0 < (11:ℕ)^m by positivity)
    rw [cyclotomic_parameter hm hζ.inv D.hp, Real.exp_lt_one_iff]
    exact neg_neg_of_pos (by positivity)
  · rw [hs,hγ]
    exact funext fun ij ↦ (ST_atPoint D.ι hζ a b ij).symm

variable [CompleteSpace K] [CharP k 11] [IsDomain O] [ValuationRing O]
  {L : Type} [Field L] [Algebra O L] [IsFractionRing O L] [Algebra F L]
  (j : L →ₐ[F] K) (hj : j.toRingHom.comp (algebraMap O L) = D.ι)
  (hz : GoodChart D.ρ X.z) (hm : 0 < m) (hζ : IsPrimitiveRoot ζ (11^m)) (ho : Lombardo X.tate u)

/-- The bound is on a conjugate and with primitive normalization. The
nonvanishing assertion concerns the original polynomial at the original point. -/
def Detects (P : MvPolynomial Cross F) (u : ℕ) (j : L →ₐ[F] K) : Prop :=
  MvPolynomial.aeval (X.coordinates Y.y) P ≠ 0 ∧
  ∃ (c : L) (γ : Absolute F), c ≠ 0 ∧
    PrimitiveScale D.ρ (P.map (algebraMap F L)) c ∧
    SmallValue (levelBudget 11 3 3 u P.totalDegree) (11^m)
      (j c * MvPolynomial.aeval (X.coordinates (Y.mark (conjugate E γ))) P)

include hj hz hm hζ ho in
theorem example_nonvanishing (P : MvPolynomial Cross F) (hP : P ≠ 0)
    (level : e * levelBudget 11 3 3 u P.totalDegree < Nat.totient (11^m)) :
    Detects Y P u j := by
  have hne : P.map (algebraMap F L) ≠ 0 := by
    rw [← map_zero (MvPolynomial.map (σ := Cross) (algebraMap F L))]
    exact (MvPolynomial.map_injective _ (algebraMap F L).injective).ne hP
  have hdeg : (P.map (algebraMap F L)).totalDegree ≤ P.totalDegree :=
    Finset.sup_mono (MvPolynomial.support_map_subset _ P)
  obtain ⟨c,a,b,hc,hscale,hab,h⟩ := paperO_theorem_4_1.fraction D hm hζ.inv level j.toRingHom hj
    X.z hz _ hne hdeg
  obtain ⟨γ,hγ⟩ := chart_conjugate Y hm hζ ho a b hab.2.2.1 hab.2.2.2
  dsimp only at h
  rw [MvPolynomial.eval₂_map, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, ← hγ,
    ← MvPolynomial.aeval_def] at h
  refine ⟨?_,c,γ,hc,hscale,h.2⟩
  intro hy
  rw [CMLevel.y, eval_conjugate] at hy
  have hv := (map_eq_zero_iff X.place X.place.injective).mp hy
  have hv' := (map_eq_zero_iff _ (conjugate E (1 : Absolute F)).injective).mp hv
  exact h.1 (by rw [eval_conjugate, hv', map_zero, map_zero])

include hj hz hm hζ ho in
theorem equation_level (P : MvPolynomial Cross F) (hP : P ≠ 0)
    (hy : MvPolynomial.aeval (X.coordinates Y.y) P = 0) :
    Nat.totient (11^m) ≤ e * levelBudget 11 3 3 u P.totalDegree :=
  le_of_not_gt fun level ↦ (example_nonvanishing Y j hj hz hm hζ ho P hP level).1 hy

end Equations

section Degree

open Real

/-- The explicit logarithmic exponent from the four-column test. -/
def rate (m : ℕ) : ℝ := ((11:ℝ)^m / log ((11:ℝ)^m)) ^ (beta 11 4)⁻¹

private theorem zero_budget (u : ℕ) : levelBudget 11 3 3 u 0 = 0 := by
  have hz : depth 11 3 0 = 0 := by
    by_contra h
    have h' := depth_minimal 11 (Nat.pos_of_ne_zero h)
    norm_num at h'
  simp [levelBudget, budget, bound, hz]

private theorem q_le_totient {m : ℕ} (hm : 0 < m) :
    (11:ℕ)^m ≤ 2 * Nat.totient (11^m) := by
  cases m with
  | zero => omega
  | succ m =>
    rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 11), pow_succ]
    omega

private theorem log_compare {q d : ℝ} (hq : 11 ≤ q) (hd : 0 ≤ d) (hdq : d ≤ q) (u : ℕ) :
    log (2 + 11^(2*u) * d) ≤ ((2*u : ℕ) + (2:ℝ)) * log q := by
  have hq0 : 0 < q := by linarith
  have h1 : 1 ≤ (11:ℝ)^(2*u) := one_le_pow₀ (by norm_num)
  have h2 : 2 ≤ q^2 - d := by nlinarith
  have hle : 2 + 11^(2*u) * d ≤ 11^(2*u) * q^2 := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ q^2 - d by linarith)]
  apply (log_le_log (by positivity) hle).trans
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, add_mul]
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left (log_le_log (by norm_num) hq)
    (by positivity)) le_rfl

/-- A constant independent of both m and the equation. -/
theorem degree_rate (e u : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m d : ℕ, 0 < m →
      Nat.totient (11^m) ≤ e * levelBudget 11 3 3 u d → rate m ≤ C * d := by
  let A : ℝ := 11^(2*u)
  let b := beta 11 4
  let G := growthConstant 11 4 3
  let L : ℝ := ((2*u : ℕ) : ℝ) + 2
  let C := max (1 / log 2) (2 * e * G * A^b * L)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < 1 / log 2) (le_max_left _ _)
  have hb : 1 ≤ b := le_trans (by norm_num : (1:ℝ) ≤ 9.300) beta_4_11_explicit.1.le
  have hb' : 0 < b := by linarith
  have hA : 0 < A := by unfold A; positivity
  have hG : 0 ≤ G := by
    have h11 := log_pos (by norm_num : (1:ℝ) < 11)
    have h46 := log_pos (by norm_num : (1:ℝ) < 2 + 4 * 11)
    change 0 ≤ (1 / log 2 + 1 / log (11:ℕ)) * ((4:ℕ) * (11:ℝ)) *
      (log (2 + (4:ℕ) * (11:ℝ)) / log 2 + b)
    push_cast
    positivity
  refine ⟨C^b⁻¹, rpow_pos_of_pos hC _, ?_⟩
  intro m d hm h
  have hd : 1 ≤ d := by
    by_contra! h0
    rw [show d = 0 by omega, zero_budget, mul_zero] at h
    exact (Nat.totient_pos.mpr (by positivity : 0 < (11:ℕ)^m)).not_ge h
  let q : ℝ := 11^m
  have hq : 11 ≤ q := le_self_pow₀ (by norm_num) hm.ne'
  have hq0 : 0 < q := by linarith
  have hl : log 2 ≤ log q := log_le_log (by norm_num) (by linarith)
  have hlq := h2.trans_le hl
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have hmain : q / log q ≤ C * (d:ℝ)^b := by
    rcases le_total q (d:ℝ) with hqd | hdq
    · calc
        _ ≤ (d:ℝ)^b / log 2 :=
          div_le_div₀ (by positivity) (hqd.trans (self_le_rpow_of_one_le hd' hb)) h2 hl
        _ = 1 / log 2 * (d:ℝ)^b := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hp : q ≤ 2 * (e:ℝ) * (levelBudget 11 3 3 u d : ℝ) := by
      have hn := (q_le_totient hm).trans (Nat.mul_le_mul_left 2 h)
      unfold q
      rw [mul_assoc]
      exact_mod_cast hn
    have hg : (levelBudget 11 3 3 u d : ℝ) ≤
        G * ((A * d)^b * log (2 + A * d)) := by
      have hg' := paperO_theorem_1_1.growth 11 3 3 (d := 11^(2*u) * d)
        (Nat.mul_pos (by positivity) hd)
      simpa only [levelBudget, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hg'
    have hs : log (2 + A * d) ≤ L * log q := log_compare hq hd0.le hdq u
    apply (div_le_iff₀ hlq).mpr
    calc
      _ ≤ 2 * (e:ℝ) * (G * ((A * d)^b * log (2 + A * d))) :=
        hp.trans (mul_le_mul_of_nonneg_left hg (by positivity))
      _ ≤ 2 * (e:ℝ) * (G * ((A * d)^b * (L * log q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hs (by positivity)) hG) (by positivity)
      _ = (2 * e * G * A^b * L) * (d:ℝ)^b * log q := by
        rw [Real.mul_rpow hA.le hd0.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hlq.le
  have hr := rpow_le_rpow (by positivity) hmain (inv_nonneg.mpr hb'.le)
  rw [Real.mul_rpow hC.le (by positivity), Real.rpow_rpow_inv hd0.le hb'.ne'] at hr
  exact hr

end Degree

section Example

variable {F O k K L : Type} [Field F] [CommRing O] [Field k] [NormedField K]
  [Algebra F K] [Field L] [Algebra F L] [Algebra O L] {e : ℕ}
  {D : LocalData O k K 11 e} {X : CMModel F D.ι}

/-- The conclusion at a single level. The point is the marked all-ones
quotient. The lower and upper bounds on field degree work even for m < u. -/
structure ExampleAt {E : Type} [Field E] [Algebra F E]
    [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
    {m : ℕ} {ζ : K} (Y : CMLevel X E m ζ) (j : L →ₐ[F] K) (u : ℕ) (C : ℝ) : Prop where
  base : Y.y = Y.quotient (Hα (residueBlock (11^m) (fun _ ↦ 1) (fun _ ↦ 1))) ∧
    X.Isogenous X.A Y.y ∧ X.IsCM Y.y ∧ X.disc Y.y ∧
    X.coordinates Y.y = fun i ↦ X.place (algebraMap E (AlgebraicClosure F) (Y.value i))
  degree : (11^(m-u))^7 ≤ Module.finrank F E ∧ Module.finrank F E ≤ (Nat.totient (11^m))^7
  conjugates : ∀ a b : Half → ℕ, (∀ i, a i ≡ 1 [MOD 11^u]) → (∀ j, b j ≡ 1 [MOD 11^u]) →
    ∃ γ : Absolute F, X.coordinates (Y.mark (conjugate E γ)) = chartPoint D.ι ζ⁻¹ X.z a b
  detection : ∀ P : MvPolynomial Cross F, P ≠ 0 →
    e * levelBudget 11 3 3 u P.totalDegree < Nat.totient (11^m) → Detects Y P u j
  equations : ∀ P : MvPolynomial Cross F, P ≠ 0 → MvPolynomial.aeval (X.coordinates Y.y) P = 0 →
    Nat.totient (11^m) ≤ e * levelBudget 11 3 3 u P.totalDegree ∧
    rate m ≤ C * P.totalDegree

/-- The field of the point and its equation may vary with m. The depth u,
chart and coefficient maps are fixed before the uniform constant is chosen. -/
def UniformExample (D : LocalData O k K 11 e) (X : CMModel F D.ι) (j : L →ₐ[F] K) (u : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
    {m : ℕ} {ζ : K}, 0 < m → IsPrimitiveRoot ζ (11^m) →
    ∀ Y : CMLevel X E m ζ, ExampleAt (D := D) Y j u C

/-- A realization at one level, with its own number-field extension. -/
structure Realization {ι : O →+* K} (X : CMModel F ι) (m : ℕ) where
  E : Type
  [field : Field E]
  [extension : Algebra F E]
  [finite : FiniteDimensional F E]
  [sep : Algebra.IsSeparable F E]
  [embed : Algebra E (AlgebraicClosure F)]
  [tower : IsScalarTower F E (AlgebraicClosure F)]
  ζ : K
  primitive : IsPrimitiveRoot ζ (11^m)
  level : CMLevel X E m ζ

attribute [local instance] Realization.field Realization.extension Realization.finite
  Realization.sep Realization.embed Realization.tower

/-- The sequence statement. The field-degree constants and the bound on
equations are uniform in all positive levels. -/
def SequenceEstimate (D : LocalData O k K 11 e) (X : CMModel F D.ι) (j : L →ₐ[F] K)
    (u : ℕ) : Prop :=
  (∀ m : ℕ+, Nonempty (Realization X m)) →
  ∃ C : ℝ, 0 < C ∧ ∃ y : ℕ+ → X.Point, ∀ m : ℕ+, ∃ R : Realization X m,
    y m = R.level.y ∧ X.IsCM (y m) ∧ X.Isogenous X.A (y m) ∧ X.disc (y m) ∧
    (11^(m:ℕ))^7 ≤ (11^u)^7 * Module.finrank F R.E ∧
    Module.finrank F R.E ≤ (11^(m:ℕ))^7 ∧
    ExampleAt (D := D) R.level j u C ∧
    ∀ P : MvPolynomial Cross F, P ≠ 0 → MvPolynomial.aeval (X.coordinates (y m)) P = 0 →
      rate m ≤ C * P.totalDegree

theorem sequence_of_levels {u : ℕ} {j : L →ₐ[F] K} (h : UniformExample D X j u) :
    SequenceEstimate D X j u := by
  intro levels
  let R := fun m : ℕ+ ↦ Classical.choice (levels m)
  obtain ⟨C,hC,hall⟩ := h
  refine ⟨C,hC,fun m ↦ (R m).level.y,fun m ↦ ?_⟩
  have hm := hall m.2 (R m).primitive (R m).level
  refine ⟨R m,rfl,hm.base.2.2.1,hm.base.2.1,hm.base.2.2.2.1,?_,?_,hm,
    fun P hP hy ↦ (hm.equations P hP hy).2⟩
  · calc
      _ ≤ (11^(u + ((m:ℕ)-u)))^7 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) _
      _ = (11^u)^7 * (11^((m:ℕ)-u))^7 := by rw [pow_add, mul_pow]
      _ ≤ _ := Nat.mul_le_mul_left _ hm.degree.1
  · exact hm.degree.2.trans (Nat.pow_le_pow_left (Nat.totient_le _) _)

/-- The global input includes identification of the CM Tate representation
in the given bases. Dedekind, the group computation and quadratic
disjointness are separated from the open-image assertion. -/
def OpenImageInput {ι : O →+* K} (X : CMModel F ι) : Prop :=
  CentreFacts → Nonempty ((g ℚ).Gal ≃* Equiv.Perm (Fin 8)) →
  Irreducible (Polynomial.X^2 - Polynomial.C (-7) : Polynomial (g ℚ).SplittingField) →
  ∃ u, Lombardo X.tate u

variable [CompleteSpace K] [IsUltrametricDist K] [CharP k 11] [IsDomain O] [ValuationRing O]
  [IsFractionRing O L] (j : L →ₐ[F] K) (hj : j.toRingHom.comp (algebraMap O L) = D.ι)
  (hz : GoodChart D.ρ X.z)

include hj hz in
theorem cm_example {u : ℕ} (ho : Lombardo X.tate u) : UniformExample D X j u := by
  obtain ⟨C,hC,hbound⟩ := degree_rate e u
  refine ⟨C,hC,?_⟩
  intro E _ _ _ _ _ _ m ζ hm hζ Y
  refine ⟨Y.base, ⟨orbit_lower Y hζ ho, orbit_upper Y⟩, chart_conjugate Y hm hζ ho,
    example_nonvanishing Y j hj hz hm hζ ho, ?_⟩
  intro P hP hy
  have hl := equation_level Y j hj hz hm hζ ho P hP hy
  exact ⟨hl, hbound _ _ hm hl⟩

include hj hz in
theorem cm_from_centre (hd : Dedekind) (image : OpenImageInput X) :
    ∃ u, Lombardo X.tate u ∧ UniformExample D X j u ∧ SequenceEstimate D X j u := by
  obtain ⟨u,ho⟩ := image centre_facts (full_galois_group hd) quadratic_disjoint
  have h := cm_example j hj hz ho
  exact ⟨u,ho,h,sequence_of_levels h⟩

end Example

/-- Section 5, with the independent geometric and global inputs visible
in the type. In particular, the finite group computation does not assume
that the reduction table by itself is a theorem about Frobenius. -/
structure Theorem51 : Prop where
  centre : CentreFacts
  disjoint : Irreducible (Polynomial.X^2 - Polynomial.C (-7) : Polynomial (g ℚ).SplittingField)
  symmetric : Dedekind → Nonempty ((g ℚ).Gal ≃* Equiv.Perm (Fin 8))
  sizes : Fintype.card Eight = 8 ∧ Fintype.card Cross = 16 ∧
    theta 11 4 = 34/44 ∧ beta 11 4 = Real.log 11 / Real.log (44/34)
  parameters : ∀ (R : Type) [Fintype R], Fintype.card (Params R) = (Fintype.card R)^7
  kernel : ∀ {q : ℕ} [NeZero q] (B : Cross → ZMod q),
    (symmetricBlock B).IsSymm ∧ Nat.card (Hα B) = q^16 ∧ Isotropic B
  character : ∀ {K : Type} [NormedField K] {q : ℕ} [NeZero q] {ζ : K},
    IsPrimitiveRoot ζ q → ∀ (a b : Half → ℕ) (ij : Cross),
    ST ζ (residueBlock q a b) ij = ζ ^ (-((Q a b ij : ℕ) : ℤ)) - 1
  family : ∀ {F O k K L : Type} [Field F] [CommRing O] [Field k] [NormedField K]
    [Algebra F K] [Field L] [Algebra F L] [Algebra O L] {e : ℕ}
    {D : LocalData O k K 11 e} {X : CMModel F D.ι} {u : ℕ} {j : L →ₐ[F] K},
    UniformExample D X j u → SequenceEstimate D X j u
  atDepth : ∀ {F O k K L : Type} [Field F] [CommRing O] [Field k] [NormedField K]
    [Algebra F K] [Field L] [Algebra F L] [Algebra O L] {e : ℕ}
    {D : LocalData O k K 11 e} {X : CMModel F D.ι}
    [CompleteSpace K] [IsUltrametricDist K] [CharP k 11] [IsDomain O] [ValuationRing O]
    [IsFractionRing O L] (j : L →ₐ[F] K), j.toRingHom.comp (algebraMap O L) = D.ι →
    GoodChart D.ρ X.z → ∀ {u : ℕ}, Lombardo X.tate u → UniformExample D X j u
  fromCentre : ∀ {F O k K L : Type} [Field F] [CommRing O] [Field k] [NormedField K]
    [Algebra F K] [Field L] [Algebra F L] [Algebra O L] {e : ℕ}
    {D : LocalData O k K 11 e} {X : CMModel F D.ι}
    [CompleteSpace K] [IsUltrametricDist K] [CharP k 11] [IsDomain O] [ValuationRing O]
    [IsFractionRing O L] (j : L →ₐ[F] K), j.toRingHom.comp (algebraMap O L) = D.ι →
    GoodChart D.ρ X.z → Dedekind → OpenImageInput X →
    ∃ u, Lombardo X.tate u ∧ UniformExample D X j u ∧ SequenceEstimate D X j u

theorem paperO_theorem_5_1 : Theorem51 where
  centre := centre_facts
  disjoint := quadratic_disjoint
  symmetric := full_galois_group
  sizes := dimensions
  parameters := parameter_count
  kernel B := ⟨block_symm B,Hα_order B,Hα_isotropic B⟩
  character := @ST_formula
  family := @sequence_of_levels
  atDepth := @cm_example
  fromCentre := @cm_from_centre

/-- Paper O. The formal and one-level tests are independent of the
hypotheses about the global CM realization. -/
theorem paperO_main : Theorem11 ∧ Theorem41 ∧ Theorem51 :=
  ⟨paperO_theorem_1_1, paperO_theorem_4_1, paperO_theorem_5_1⟩

end Proofs.RankOneTorsion.RT_G1
