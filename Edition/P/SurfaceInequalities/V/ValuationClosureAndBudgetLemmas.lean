/- Reading edition
Collects basic facts on valuation-bounded additive closures, divisors attached to finite
sets and lists, their budgets as maxima of valuations, effectivity, and closure properties
of valuation level sets.
-/

import P.SurfaceInequalities.B.BudgetValuationArithmetic

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]

theorem IsLocallyApproximable.over {t : Ω} {b : NormalizedPlace L t} {V : ValuationSubring K} (h : IsLocallyApproximable b.1 V) : Over L Ω V := fun c => by
  apply h
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

theorem over_top : Over L Ω (⊤ : ValuationSubring K) := fun _ => ValuationSubring.mem_top _

theorem HasNonzero2.mul {S T : Finset F} (h : HasNonzero2 S) (h' : HasNonzero2 T) : HasNonzero2 (S * T) :=
  let ⟨s, hs, h0⟩ := h
  let ⟨s', hs', hsNe7⟩ := h'
  ⟨s * s', Finset.mul_mem_mul hs hs', mul_ne_zero h0 hsNe7⟩

theorem hasNonzero_one : HasNonzero2 (1 : Finset F) := ⟨1, Finset.one_mem_one, one_ne_zero⟩

theorem hasNonzero_pair_one (u : F) : HasNonzero2 ({1, u} : Finset F) := ⟨1, by simp, one_ne_zero⟩

theorem HasNonzero2.pow {S : Finset F} (h : HasNonzero2 S) (n : ℕ) : HasNonzero2 (S ^ n) := by
  induction n with
  | zero => simpa using hasNonzero_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem HasNonzero2.prod13 {ι : Type} (s : Finset ι) {S : ι → Finset F} (h : ∀ i ∈ s, HasNonzero2 (S i)) : HasNonzero2 (∏ i ∈ s, S i) :=
  Finset.prod_induction _ _ (fun _ _ => HasNonzero2.mul) hasNonzero_one h

theorem HasNonzero2.coe_ne_zero2 {S : Finset F} (h : HasNonzero2 S) : (fun s : S => (s : F)) ≠ 0 :=
  let ⟨s, hs, h0⟩ := h
  Function.ne_iff.mpr ⟨⟨s, hs⟩, h0⟩

section Mem

variable {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] {V : ValuationSubring K}
  {γ γ' : V.ValueGroup} {G G' : Set W} {w : W}

theorem smul_mem_closure {c : K} {g : W} (hg : g ∈ G) (hc : V.valuation c ≤ γ) : c • g ∈ boundedSpan V γ G :=
  AddSubgroup.subset_closure ⟨c, g, hg, hc, rfl⟩

theorem mem_closure_one_of_mem {g : W} (hg : g ∈ G) : g ∈ boundedSpan V 1 G := by
  simpa using smul_mem_closure (V := V) (γ := 1) (c := 1) hg (by simp)

theorem closure_le_of_smul_mem {H : AddSubgroup W} (h : ∀ c : K, ∀ g ∈ G, V.valuation c ≤ γ → c • g ∈ H) : boundedSpan V γ G ≤ H :=
  (AddSubgroup.closure_le _).mpr fun _ ⟨c, g, hg, hc, e⟩ => e ▸ h c g hg hc

theorem closure_mono2 (h : γ ≤ γ') (hG : G ⊆ G') : boundedSpan V γ G ≤ boundedSpan V γ' G' :=
  closure_le_of_smul_mem fun _ _ hg hc => smul_mem_closure (hG hg) (hc.trans h)

theorem smul_mem_boundedSpan (a : K) (ha : V.valuation a * γ ≤ γ') (h : w ∈ boundedSpan V γ G) : a • w ∈ boundedSpan V γ' G :=
  closure_le_of_smul_mem (H := (boundedSpan V γ' G).comap (DistribSMul.toAddMonoidHom W a)) (fun c g hg hc => by
    change a • c • g ∈ boundedSpan V γ' G
    rw [smul_smul]
    exact smul_mem_closure hg (by rw [map_mul]; exact (mul_le_mul' le_rfl hc).trans ha)) h

theorem closure_le_mul_of_mem (hG : ∀ g ∈ G, g ∈ boundedSpan V γ' G') : boundedSpan V γ G ≤ boundedSpan V (γ * γ') G' :=
  closure_le_of_smul_mem fun c g hg hc => smul_mem_boundedSpan c (mul_le_mul' hc le_rfl) (hG g hg)

theorem map_mem_of_mem (f : W →ₗ[K] W') (h : w ∈ boundedSpan V γ G) : f w ∈ boundedSpan V γ (f '' G) :=
  closure_le_of_smul_mem (H := (boundedSpan V γ (f '' G)).comap f.toAddMonoidHom) (fun c g hg hc => by
    change f (c • g) ∈ boundedSpan V γ (f '' G)
    rw [map_smul]
    exact smul_mem_closure ⟨g, hg, rfl⟩ hc) h

theorem exists_preimage_mem_boundedSpan (f : W →ₗ[K] W') {z : W'} (h : z ∈ boundedSpan V γ (f '' G)) : ∃ w ∈ boundedSpan V γ G, f w = z :=
  closure_le_of_smul_mem (H := (boundedSpan V γ G).map f.toAddMonoidHom) (fun c _ hg hc => by
    obtain ⟨g, hg, rfl⟩ := hg
    exact ⟨c • g, smul_mem_closure hg hc, by simp⟩) h

theorem mem_span_of (h : w ∈ boundedSpan V γ G) : w ∈ Submodule.span K G :=
  closure_le_of_smul_mem (H := (Submodule.span K G).toAddSubgroup) (fun c _ hg _ => Submodule.smul_mem _ c (Submodule.subset_span hg)) h

theorem valuation_le_of_mem_closure {S : Set K} {a : K} (hS : ∀ s ∈ S, V.valuation s ≤ γ') (h : a ∈ boundedSpan V γ S) :
    V.valuation a ≤ γ * γ' := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨c, g, hg, hc, rfl⟩ := h
    rw [smul_eq_mul, map_mul]
    exact mul_le_mul' hc (hS g hg)
  | zero => simp
  | add _ _ _ _ h h' => exact V.valuation.map_add_le h h'
  | neg _ _ h => rwa [Valuation.map_neg]

theorem mem_boundedSpan_finset_iff {G : Finset W} : w ∈ boundedSpan V γ (G : Set W) ↔
    ∃ c : W → K, (∀ g ∈ G, V.valuation (c g) ≤ γ) ∧ w = ∑ g ∈ G, c g • g := by
  refine ⟨fun h => ?_, fun ⟨c, hc, e⟩ => e ▸ sum_mem fun g hg => smul_mem_closure hg (hc g hg)⟩
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨c, g, hg, hc, rfl⟩ := h
    refine ⟨fun z => if z = g then c else 0, fun z _ => ?_, ?_⟩
    · by_cases h : z = g <;> simp [h, hc]
    · simp [ite_smul, Finset.mem_coe.mp hg]
  | zero => exact ⟨0, by simp, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨c, hc, rfl⟩ := h
    obtain ⟨c', hc', rfl⟩ := h'
    exact ⟨c + c', fun g hg => V.valuation.map_add_le (hc g hg) (hc' g hg), by
      simp [add_smul, Finset.sum_add_distrib]⟩
  | neg _ _ h =>
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨-c, fun g hg => by simpa using hc g hg, by simp⟩

theorem mem_localLattice_iff_closure_one {G : Finset W} : w ∈ unitSubmodule G V ↔ w ∈ boundedSpan V 1 (G : Set W) := by
  refine ⟨fun h => ?_, fun h => closure_le_of_smul_mem (H := (unitSubmodule G V).toAddSubgroup) (fun c g hg hc => ?_) h⟩
  · induction h using Submodule.span_induction with
    | mem g hg => exact mem_closure_one_of_mem hg
    | zero => exact zero_mem _
    | add _ _ _ _ h h' => exact add_mem h h'
    | smul a _ _ h => exact smul_mem_boundedSpan (a : K) (by simp) h
  · exact (unitSubmodule G V).smul_mem ⟨c, (V.valuation_le_one_iff c).mp hc⟩ (Submodule.subset_span hg)

theorem mul_mem_boundedSpan_mul {A : Type} [CommRing A] [Algebra K A] {G G' : Set A} {a a' : A} (h : a ∈ boundedSpan V γ G)
    (h' : a' ∈ boundedSpan V γ' G') : a * a' ∈ boundedSpan V (γ * γ') (G * G') := by
  refine closure_le_of_smul_mem (H := (boundedSpan V (γ * γ') (G * G')).comap (AddMonoidHom.mulRight a')) (fun c g hg hc => ?_) h
  change c • g * a' ∈ boundedSpan V (γ * γ') (G * G')
  rw [smul_mul_assoc]
  refine smul_mem_boundedSpan c (mul_le_mul' hc le_rfl) (closure_mono2 le_rfl ?_ (map_mem_of_mem (LinearMap.mulLeft K g) h'))
  rintro _ ⟨g', hg', rfl⟩
  exact Set.mul_mem_mul hg hg'

end Mem

variable [Algebra F K]

theorem HasNonzero2.algebraMap_comp_coe_ne_zero {S : Finset F} (h : HasNonzero2 S) : (algebraMap F K ∘ fun s : S => (s : F)) ≠ 0 :=
  let ⟨s, hs, h0⟩ := h
  Function.ne_iff.mpr ⟨⟨s, hs⟩, by simpa using h0⟩

theorem listPoleDivisor_nil : listPoleDivisor K ([] : List F) = 0 := rfl

theorem listPoleDivisor_cons (u : F) (l : List F) : listPoleDivisor K (u :: l) = finsetDivisor K {1, u} + listPoleDivisor K l := rfl

theorem listPoleDivisor_append (l l' : List F) : listPoleDivisor K (l ++ l') = listPoleDivisor K l + listPoleDivisor K l' := by simp [listPoleDivisor]

theorem mono_add {σ : Type} [Fintype σ] (M : σ → RationalDivisor K) (α β : σ →₀ ℕ) : mono M (α + β) = mono M α + mono M β := by
  simp [mono, add_smul, Finset.sum_add_distrib]

theorem mono_single_one {σ : Type} [Fintype σ] (M : σ → RationalDivisor K) (i : σ) : mono M (Finsupp.single i 1) = M i := by
  simp [mono, Finsupp.single_apply, ite_smul]

theorem mono_add_const {σ : Type} [Fintype σ] (M : σ → RationalDivisor K) (E : RationalDivisor K) (α : σ →₀ ℕ) :
    mono (fun i => M i + E) α = mono M α + ((∑ i, α i : ℕ) : ℚ) • E := by
  simp [mono, Finset.sum_add_distrib, Finset.sum_smul]

variable {t : Ω} {x : K} {B : RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ}

theorem pairing_closure_effective_nonneg (hB : IsIntersectionPairing L t x B) {S : Finset F} (h : HasNonzero2 S) {D : RationalDivisor K} (hD : Vojta L Ω D) : 0 ≤ B (finsetDivisor K S) D := by
  obtain ⟨T, -, e⟩ := exists_scheme_weightLevelSet_eq_single (h.algebraMap_comp_coe_ne_zero (K := K))
  rw [finsetDivisor, e]
  exact hB.hNonneg61 T D hD

variable [IsAlgClosed K]

theorem budget_valClosure_eq_sup {S : Finset F} (h : HasNonzero2 S) (V : ValuationSubring K) :
    divisorValue (finsetDivisor K S) V = S.sup fun s => V.valuation (algebraMap F K s) := by
  rw [finsetDivisor, budget_closure_eq_sup h.algebraMap_comp_coe_ne_zero]
  exact Finset.sup_attach S fun s => V.valuation (algebraMap F K s)

theorem valuation_le_budget_valClosure {S : Finset F} (h : HasNonzero2 S) (V : ValuationSubring K) {s : F} (hs : s ∈ S) :
    V.valuation (algebraMap F K s) ≤ divisorValue (finsetDivisor K S) V :=
  budget_valClosure_eq_sup h V ▸ Finset.le_sup (f := fun s => V.valuation (algebraMap F K s)) hs

theorem exists_valuation_eq_budget_valClosure {S : Finset F} (h : HasNonzero2 S) (V : ValuationSubring K) :
    ∃ s ∈ S, V.valuation (algebraMap F K s) = divisorValue (finsetDivisor K S) V := by
  obtain ⟨s, hs, e⟩ := Finset.exists_mem_eq_sup S ⟨_, h.choose_spec.1⟩ fun s => V.valuation (algebraMap F K s)
  exact ⟨s, hs, by rw [budget_valClosure_eq_sup h, e]⟩

theorem budget_pair_eq_max (u : F) (V : ValuationSubring K) : divisorValue (finsetDivisor K {1, u}) V = max 1 (V.valuation (algebraMap F K u)) := by
  simp [budget_valClosure_eq_sup (hasNonzero_pair_one u)]

theorem divisorValue_genericFiber_eq_max (t : Ω) (V : ValuationSubring K) : divisorValue (eval2 K t) V = max 1 (V.valuation (algebraMap Ω K t)) := by
  rw [eval2, budget_closure_eq_sup (Function.ne_iff.mpr ⟨0, by simp⟩)]
  simp [Fin.univ_succ]

theorem budget_valClosure_one (V : ValuationSubring K) : divisorValue (finsetDivisor K (1 : Finset F)) V = 1 := by
  obtain ⟨s, hs, e⟩ := exists_valuation_eq_budget_valClosure (K := K) (hasNonzero_one (F := F)) V
  rw [← e, Finset.mem_one.mp hs]; simp

theorem budget_valClosure_mul {S T : Finset F} (h : HasNonzero2 S) (h' : HasNonzero2 T) (V : ValuationSubring K) :
    divisorValue (finsetDivisor K (S * T)) V = divisorValue (finsetDivisor K S) V * divisorValue (finsetDivisor K T) V := by
  apply le_antisymm
  · obtain ⟨s, hs, e⟩ := exists_valuation_eq_budget_valClosure (K := K) (h.mul h') V
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hs
    rw [← e, map_mul, map_mul]
    exact mul_le_mul' (valuation_le_budget_valClosure h V ha) (valuation_le_budget_valClosure h' V hb)
  · obtain ⟨a, ha, e⟩ := exists_valuation_eq_budget_valClosure (K := K) h V
    obtain ⟨b, hb, e'⟩ := exists_valuation_eq_budget_valClosure (K := K) h' V
    rw [← e, ← e', ← map_mul, ← map_mul]
    exact valuation_le_budget_valClosure (h.mul h') V (Finset.mul_mem_mul ha hb)

theorem budget_valClosure_pow {S : Finset F} (h : HasNonzero2 S) (n : ℕ) (V : ValuationSubring K) :
    divisorValue (finsetDivisor K (S ^ n)) V = divisorValue (finsetDivisor K S) V ^ n := by
  induction n with
  | zero => simp [budget_valClosure_one]
  | succ n ih => rw [pow_succ, budget_valClosure_mul (h.pow n) h, ih, pow_succ]

theorem budget_valClosure_prod {ι : Type} (s : Finset ι) {S : ι → Finset F} (h : ∀ i ∈ s, HasNonzero2 (S i)) (V : ValuationSubring K) :
    divisorValue (finsetDivisor K (∏ i ∈ s, S i)) V = ∏ i ∈ s, divisorValue (finsetDivisor K (S i)) V := by
  induction s using Finset.induction_on with
  | empty => simp [budget_valClosure_one]
  | insert i s hi ih =>
    have h' : ∀ j ∈ s, HasNonzero2 (S j) := fun j hj => h j (by simp [hj])
    rw [Finset.prod_insert hi, Finset.prod_insert hi, budget_valClosure_mul (h i (by simp)) (HasNonzero2.prod13 s h'), ih h']

theorem mono_comparable_valClosure_prod {J : Type} [Fintype J] {S : J → Finset F} (h : ∀ j, HasNonzero2 (S j)) (α : J →₀ ℕ) :
    MutuallyComparable L Ω (mono (fun j => finsetDivisor K (S j)) α) (finsetDivisor K (∏ j, S j ^ α j)) := fun V _ => by
  rw [divisorValue_mono, budget_valClosure_prod _ fun j _ => (h j).pow _]
  exact Finset.prod_congr rfl fun j _ => (budget_valClosure_pow (h j) _ V).symm

theorem effective_valClosure {S : Finset F} (h : HasNonzero2 S) : Vojta L Ω (finsetDivisor K S) :=
  let ⟨s, hs, h0⟩ := h
  effective_iff_exists_valuation_le.mpr ⟨algebraMap F K s, by simpa using h0, fun V _ => valuation_le_budget_valClosure h V hs⟩

theorem exists_valClosure_comparable_list (l : List F) : ∃ S : Finset F, HasNonzero2 S ∧ MutuallyComparable L Ω (listPoleDivisor K l) (finsetDivisor K S) := by
  induction l with
  | nil => exact ⟨1, hasNonzero_one, fun V _ => by rw [listPoleDivisor_nil, budget_zero, budget_valClosure_one]⟩
  | cons u l ih =>
    obtain ⟨S, h, e⟩ := ih
    exact ⟨{1, u} * S, (hasNonzero_pair_one u).mul h, fun V hV => by rw [listPoleDivisor_cons, divisorValue_add, budget_valClosure_mul (hasNonzero_pair_one u) h, e V hV]⟩

omit [IsAlgClosed K] in
theorem IsPrincipalDifference.congr {N N' : RationalDivisor K} (h : IsPrincipalDifference L Ω F N) (e : MutuallyComparable L Ω N' N) : IsPrincipalDifference L Ω F N' :=
  let ⟨S, T, a, b, c⟩ := h
  ⟨S, T, a, b, fun V hV => (e V hV).trans (c V hV)⟩

theorem towerSubmodules_valClosure {S : Finset F} (h : HasNonzero2 S) : IsPrincipalDifference L Ω F (finsetDivisor K S) :=
  ⟨S, 1, h, hasNonzero_one, fun V _ => by rw [budget_sub, budget_valClosure_one, div_one]⟩

omit [IsAlgClosed K] in
theorem towerSubmodules_zero : IsPrincipalDifference L Ω F (0 : RationalDivisor K) := ⟨1, 1, hasNonzero_one, hasNonzero_one, fun V _ => by rw [sub_self]⟩

theorem IsPrincipalDifference.add {N N' : RationalDivisor K} (h : IsPrincipalDifference L Ω F N) (h' : IsPrincipalDifference L Ω F N') : IsPrincipalDifference L Ω F (N + N') :=
  let ⟨S, T, a, b, c⟩ := h
  let ⟨S', T', a', b', c'⟩ := h'
  ⟨S * S', T * T', a.mul a', b.mul b', fun V hV => by
    rw [divisorValue_add, c V hV, c' V hV, budget_sub, budget_sub, budget_sub, budget_valClosure_mul a a', budget_valClosure_mul b b', div_mul_div_comm]⟩

theorem IsPrincipalDifference.neg2 {N : RationalDivisor K} (h : IsPrincipalDifference L Ω F N) : IsPrincipalDifference L Ω F (-N) :=
  let ⟨S, T, a, b, c⟩ := h
  ⟨T, S, b, a, fun V hV => by rw [budget_neg, c V hV, budget_sub, budget_sub, inv_div]⟩

theorem IsPrincipalDifference.sub2 {N N' : RationalDivisor K} (h : IsPrincipalDifference L Ω F N) (h' : IsPrincipalDifference L Ω F N') : IsPrincipalDifference L Ω F (N - N') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg2

theorem IsPrincipalDifference.nat_cast_smul {N : RationalDivisor K} (h : IsPrincipalDifference L Ω F N) (n : ℕ) : IsPrincipalDifference L Ω F ((n : ℚ) • N) := by
  induction n with
  | zero => simpa using towerSubmodules_zero
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul]; exact ih.add h

theorem IsPrincipalDifference.mono {σ : Type} [Fintype σ] {M : σ → RationalDivisor K} (h : ∀ i, IsPrincipalDifference L Ω F (M i)) (α : σ →₀ ℕ) :
    IsPrincipalDifference L Ω F (mono M α) :=
  Finset.sum_induction _ _ (fun _ _ => IsPrincipalDifference.add) towerSubmodules_zero fun i _ => (h i).nat_cast_smul _

theorem towerSubmodules_listPoleDivisor (l : List F) : IsPrincipalDifference L Ω F (listPoleDivisor K l) :=
  let ⟨_, h, e⟩ := exists_valClosure_comparable_list (L := L) (Ω := Ω) (K := K) l
  (towerSubmodules_valClosure h).congr e

theorem effective_listPoleDivisor (l : List F) : Vojta L Ω (listPoleDivisor K l) :=
  let ⟨_, h, e⟩ := exists_valClosure_comparable_list (L := L) (Ω := Ω) (K := K) l
  e.toMvPolynomial3.of_equivalent (effective_valClosure h)

variable [Algebra Ω F] [IsScalarTower Ω F K] {y : F}

omit [IsAlgClosed K] in
theorem nonconstant_singleton_of_map_eq (hx : FunctionFieldBase Ω x) (hy : algebraMap F K y = x) : AllNonconstant Ω [y] := fun u hu c e => by
  rw [List.mem_singleton.mp hu] at e
  apply hx.trans
  rw [← hy, e, ← IsScalarTower.algebraMap_apply]
  exact isAlgebraic_algebraMap c

omit [IsAlgClosed K] in
theorem one_le_finrank_adjoin [IsCurveFunctionField Ω F] (hc : FunctionFieldInputs) (hx : FunctionFieldBase Ω x) (hy : algebraMap F K y = x) :
    (1 : ℝ) ≤ finrank Ω⟮y⟯ F := by
  have := (hc.poleDegree Ω F y (nonconstant_singleton_of_map_eq hx hy y (by simp))).1
  exact_mod_cast Module.finrank_pos

omit [IsAlgClosed K] in
theorem valuationLevelSet_closed (N : RationalDivisor K) : IsLatticeFamily Ω (boundedElements F N) := fun V =>
  ⟨by simp [boundedElements], fun a ha b hb => by simpa [boundedElements] using V.valuation.map_add_le ha hb, fun c hc a ha => by
    simp only [boundedElements, Set.mem_setOf_eq, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr hc)).trans ha⟩

omit [IsScalarTower Ω F K] in
theorem valuationLevelSet_localData (N : RationalDivisor K) : SectionFamilyProperties L Ω F (fun D => boundedElements F (N + D)) fun _ : Unit => N where
  of_mutually_comparable D D' h V hV := by simp only [boundedElements, divisorValue_add, h V hV]
  down D u V φ h h' := by
    simp only [boundedElements, Set.mem_setOf_eq, ← add_assoc, divisorValue_add (N + D), budget_pair_eq_max, smul_eq_mul, map_mul] at h h' ⊢
    rcases le_total (V.valuation (algebraMap F K u)) 1 with hu | hu
    · rwa [max_eq_left hu, mul_one] at h
    · rw [max_eq_right hu, mul_comm] at h'
      exact le_of_mul_le_mul_right h' (zero_lt_one.trans_le hu)
  up D u V φ h ψ h' := by
    simp only [boundedElements, Set.mem_setOf_eq, ← add_assoc, divisorValue_add (N + D), budget_pair_eq_max, smul_eq_mul, map_add] at h h' ⊢
    refine V.valuation.map_add_le (h.trans (le_mul_of_one_le_right' (le_max_left _ _))) ?_
    rw [map_mul, map_mul, mul_comm]
    exact mul_le_mul' h' (le_max_right _ _)
  orderedProjections := ⟨inferInstance, fun _ => LinearMap.id, fun _ _ _ _ h => ⟨fun h => h (), fun _ _ => h⟩⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
