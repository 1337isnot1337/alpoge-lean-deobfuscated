/- Reading edition
Restricts filtration pairs along disjoint embeddings into compatible glued copies, proves
weight maps are additive and homogeneous from integral Gram formulas, and boxes finitely
many compatible pairs into one.
-/

module

public import P.PrimeCoordinates.N.NormalizedScalingIntoPrimeInterval

public import P.PrimeCoordinates.D.DiagonalCopyActionEmbeddings

import P.Auxiliary.M.MetricConeGramBasics

@[expose] public section

open MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.LogCircle

open MetricCone EquivariantFiltrationPair

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {L : Type}

theorem linearIndependent_pair_basisVectors {i j : ℕ} (h : i ≠ j) : LinearIndependent (ZMod p) ![e p i, e p j] :=
  LinearIndependent.pair_iff.2 fun s u hsu => by
    simpa [e, h, h.symm] using And.intro (congrArg (· i) hsu) (congrArg (· j) hsu)

theorem cancels_at_of_compatible {X Y : EquivariantFiltrationPair a} (h : Compatible3 X Y) (i j : ℕ) : Y.cancelsAt i
    (X.f j) ∧ Y.cancelsAt i (X.h j) := by
  have hii : coordForm2 p i (e p i) ≠ 0 := by simp
  refine ⟨h.cancelsOnSteps_F (admissible_coordForm i) hii (e_ne_zero2 j) ?_, h.cancelsOnSteps_H (admissible_coordForm i) hii
      (admissible_coordForm j) ?_⟩ <;>
  · by_cases hij : i = j
    · exact Or.inr ⟨1, by rw [one_smul, hij]⟩
    · exact Or.inl (by simp [hij, Ne.symm hij])

section Block

variable [Fintype L] {t : L → ℕ ↪ ℕ} (ht : IsSeparatedSupport t) {δ : finitaryGL p →* finitaryGL p}
    (hδ : IsDiagonalCopyAction t Finset.univ δ)

include ht hδ

theorem filtrationPairAxioms_embed (X : EquivariantFiltrationPair a) (l : L) :
    FiltrationPairAxioms (a.comp δ) (fun d => X.F (embedVector (t l) d)) fun φ => X.H (embedForm (t l) φ) := by
  have hIndicesNe : t l 0 ≠ t l 1 := (t l).injective.ne zero_ne_one
  have hCoordFormsIndependent : LinearIndependent (ZMod p) ![coordForm2 p (t l 0), coordForm2 p (t l 1)] :=
    LinearIndependent.pair_iff.2 fun s u hsu => by
      simpa [hIndicesNe, hIndicesNe.symm] using
        And.intro (LinearMap.congr_fun hsu (e p (t l 0))) (LinearMap.congr_fun hsu (e p (t l 1)))
  have span : ∀ {V : Type} [AddCommGroup V] [Module (ZMod p) V] (x y : V),
      Submodule.span (ZMod p) {x + y, y} = Submodule.span (ZMod p) {x, y} := fun {V} _ _ x y => by
    have m := fun {s : Set V} {z : V} (h : z ∈ s) => Submodule.subset_span (R := ZMod p) h
    apply le_antisymm <;> rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      refine ⟨?_, m (by simp)⟩
    · exact Submodule.add_mem _ (m (by simp)) (m (by simp))
    · simpa using Submodule.sub_mem _ (m (Set.mem_insert (x + y) {y})) (m (by simp : y ∈ ({x + y, y} : Set _)))
  constructor
  · intro g d hd
    rw [GroupAction2.induced_comp, X.F_equivariant2 _ _ (embedVector_ne_zero hd), (hδ g).1 l (Finset.mem_univ _)]
  · intro g φ hφ
    rw [GroupAction2.induced_comp, X.H_equivariant _ _ (hφ.embedForm _)]
    exact congrArg X.H (hδ.dualAction ht g l φ)
  · intro c d hc
    rw [map_smul, X.F_smul_weight _ _ hc]
  · intro c φ hc
    rw [show embedForm (t l) (c • φ) = c • embedForm (t l) φ from LinearMap.smul_comp _ _ _]
    exact X.H_smul_weight c _ hc
  · simpa using X.degree_norm_embed (e_ne_zero2 (t l 0))
  · simpa using X.filtration_compatible (admissible_coordForm (t l 0)) (by simp)
  · simpa using X.compatible_refl.gram_F_F_of_linearIndependent (linearIndependent_pair_basisVectors hIndicesNe)
  · simpa [Ne.symm hIndicesNe] using X.compatible_refl.gram_F_H_of_ne_zero (admissible_coordForm (t l 1)) (e_ne_zero2 (t l 0))
  · simpa using X.compatible_refl.gram_H_H_of_linearIndependent (admissible_coordForm _) (admissible_coordForm _) hCoordFormsIndependent
  · simpa using X.box_F_eq_of_span_eq (LinearIndependent.pair_add_left_iff.mpr (linearIndependent_pair_basisVectors hIndicesNe)) (span _ _)
  · rw [show embedForm (t l) (coordForm2 p 0 + coordForm2 p 1) = coordForm2 p (t l 0) + coordForm2 p (t l 1) by
      rw [← embedForm_coordForm, ← embedForm_coordForm]; exact LinearMap.add_comp _ _ _]
    simpa using X.box_H_eq_of_span_eq (⟨fun e0 => by simpa [hIndicesNe] using LinearMap.congr_fun e0 (e p (t l 0)),
      ((admissible_coordForm (p := p) (t l 0)).2.and (admissible_coordForm (p := p) (t l 1)).2).mono
          fun n hn => by
        rw [LinearMap.add_apply, hn.1, hn.2, add_zero]⟩) (admissible_coordForm _)
            (LinearIndependent.pair_add_left_iff.mpr hCoordFormsIndependent) (span _ _)

def glue2 (X : EquivariantFiltrationPair a) (l : L) : EquivariantFiltrationPair (a.comp δ) := (filtrationPairAxioms_embed ht hδ X l).final_consequence

theorem glue_f (X : EquivariantFiltrationPair a) (l : L) (i : ℕ) : (glue2 ht hδ X l).f i = X.f (t l i) := congrArg X.F
    (embedVector_e (t l) i)

theorem glue_h (X : EquivariantFiltrationPair a) (l : L) (i : ℕ) : (glue2 ht hδ X l).h i = X.h (t l i) := congrArg X.H
    (embedForm_coordForm (t l) i)

theorem compatible_glue {X Y : EquivariantFiltrationPair a} (h : Compatible3 X Y) (l l' : L) : Compatible3 (glue2 ht hδ X l)
    (glue2 ht hδ Y l') := by
  have key : ∀ j, (glue2 ht hδ Y l').cancelsAt 0 ((glue2 ht hδ X l).f j) ∧
      (glue2 ht hδ Y l').cancelsAt 0 ((glue2 ht hδ X l).h j) := fun j => by
    simp only [EquivariantFiltrationPair.cancelsAt, glue_f, glue_h]
    exact cancels_at_of_compatible h _ _
  exact ⟨(key 0).1, (key 0).2, (key 1).1, (key 1).2⟩

theorem pairing_glue_eq_dite [DecidableEq L] {X Y : EquivariantFiltrationPair a} (h : Compatible3 X Y) (l l' : L) :
    pairing4 (glue2 ht hδ X l) (glue2 ht hδ Y l') = if l = l' then pairing4 X Y else 0 := by
  simp only [EquivariantFiltrationPair.pairing4, glue_f]
  split_ifs with hl
  · subst hl
    exact h.gram_F_F_same (e_ne_zero2 _)
  · exact h.gram_F_F_of_linearIndependent (linearIndependent_pair_basisVectors fun h' => Set.disjoint_left.1 (ht hl) ⟨0, rfl⟩ ⟨0, h'.symm⟩)

end Block

section Products

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {m : Measure ℝ} [IsFiniteMeasure m]
  (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {f : GaloisWeightFamily (p := p) → X}
  (hf : ∀ γ γ', pairing2 (f γ) (f γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)

include supp hf

theorem map_add_of_gram_integral {γ γ' sumProfile2 : GaloisWeightFamily} (h : ∀ μ, sumProfile2.1 μ = γ.1 μ + γ'.1 μ) : f sumProfile2 = f γ ⊞₂ f γ' := by
  have I := fun (γ γ' : GaloisWeightFamily (p := p)) => LogCircle.integrable_mul_comp supp γ.2 γ'.2
  have g : ∀ γ₀ : GaloisWeightFamily, ∫ μ, (sumProfile2.1 μ * γ₀.1 μ : ℝ) ∂m =
      ∫ μ, (γ.1 μ * γ₀.1 μ : ℝ) ∂m + ∫ μ, (γ'.1 μ * γ₀.1 μ : ℝ) ∂m := fun γ₀ => by
    rw [← integral_add (I _ _) (I _ _)]; congr 1; ext μ; simp only [h]; push_cast; ring
  have c : ∀ a b : GaloisWeightFamily (p := p), ∫ μ, (a.1 μ * b.1 μ : ℝ) ∂m = ∫ μ, (b.1 μ * a.1 μ : ℝ) ∂m :=
    fun a b => by simp only [mul_comm]
  refine AuxiliaryTheory.MetricCone.MetricCone2.eq_of_norm_le_and_sq_le_gram ((le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_left (inner_box_left_of_compatible _ _ _) two_pos.le))
  rw [normOf_box_sq, ← inner_self, ← inner_self, ← inner_self]
  simp only [hf, g, c γ sumProfile2, c γ' sumProfile2, c γ' γ]
  ring

omit supp [Fact p.Prime] [IsFiniteMeasure m] in
theorem map_smul_of_gram_integral {c : ℝ≥0} {γ γ' : GaloisWeightFamily} (h : ∀ μ, γ'.1 μ = c * γ.1 μ) : f γ' = c • f γ := by
  have e1 : ∫ μ, (γ'.1 μ * γ'.1 μ : ℝ) ∂m = c ^ 2 * ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂m := by
    rw [← integral_const_mul]; congr 1; ext μ; simp [h]; ring
  have e2 : ∫ μ, (γ'.1 μ * γ.1 μ : ℝ) ∂m = c * ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂m := by
    rw [← integral_const_mul]; congr 1; ext μ; simp [h]; ring
  refine AuxiliaryTheory.MetricCone.MetricCone2.eq_of_norm_le_and_sq_le_gram (le_of_eq ?_)
  rw [inner_smul_right2, hf, normOf_smul, mul_pow, ← inner_self, ← inner_self, hf, hf, e1, e2]
  ring

end Products

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

def profileRealizationOfIntegralPairing (P : GaloisWeightFamily (p := p) → EquivariantFiltrationPair a) (m : Measure ℝ) [fin : IsFiniteMeasure m]
    (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : ∀ γ γ', Compatible3 (P γ) (P γ'))
    (hip : ∀ γ γ', pairing4 (P γ) (P γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
    (hPreservesExtremal2 : ∀ (I : Set ℝ) (γ : GaloisWeightFamily), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) → (P γ).IsExtremal) :
    ProfileRealization (P (.const 1)) :=
  have hChain := fun γ γ' => ((hc γ γ').gram_H_H_same (admissible_coordForm 0)).trans (hip γ γ')
  { m := m, fin := fin, supp := supp, weight3 := P, inner_eq_integral_mul := hip, one := ⟨rfl, rfl⟩, indicatorProfile := hPreservesExtremal2
    add γ γ' _ h := ⟨hc γ γ', map_add_of_gram_integral supp hip h, map_add_of_gram_integral supp hChain h⟩
    smul _ _ _ h := ⟨map_smul_of_gram_integral hip h, map_smul_of_gram_integral hChain h⟩ }

variable [IsAlgClosed K]

private theorem exists_foldr_box (hM : M.mass2 = 1) (X₀ : EquivariantFiltrationPair a) (Y : L → EquivariantFiltrationPair a)
    (hY : ∀ i j, Compatible3 (Y i) (Y j)) (l : List L) (hl : l.Nodup) :
    ∃ Z : EquivariantFiltrationPair a, (∀ d, Z.F d = (l.map fun i => (Y i).F d).foldr MetricCone.box 0) ∧
      (∀ φ, Z.H φ = (l.map fun i => (Y i).H φ).foldr MetricCone.box 0) ∧
      (∀ V : EquivariantFiltrationPair a, (∀ i ∈ l, Compatible3 (Y i) V) → Compatible3 Z V ∧ pairing4 Z V =
          (l.map fun i => pairing4 (Y i) V).sum) ∧
      ((∀ i ∈ l, ∀ j ∈ l, i ≠ j → pairing4 (Y i) (Y j) = 0) → (∀ i ∈ l, (Y i).IsExtremal) →
          Z.IsExtremal) := by
  induction l with
  | nil =>
    refine ⟨0 • X₀, fun d => by simp, fun φ => by simp, fun V _ => ⟨?_, ?_⟩, fun _ _ =>
        EquivariantFiltrationPair.extremal_zero_smul hM X₀⟩
    · have h0 := (EquivariantFiltrationPair.compatible_refl V).smul 0 1
      rw [EquivariantFiltrationPair.one_smul3] at h0
      simpa [EquivariantFiltrationPair.Compatible3, EquivariantFiltrationPair.cancelsAt] using h0
    · simp [EquivariantFiltrationPair.pairing4]
  | cons i l ih =>
    obtain ⟨Z, hF, hH, hC, hU⟩ := ih (List.nodup_cons.1 hl).2
    have hCY := hC (Y i) fun j _ => hY j i
    have hs := EquivariantFiltrationPair.is_sum_box hCY.1.symm
    refine ⟨(Y i).box Z hCY.1.symm, fun d => by simp [hF], fun φ => by simp [hH], fun V hV => ?_,
        fun hUniformExists hListCondition => ?_⟩
    · have hCV := hC V fun j hj => hV j (List.mem_cons_of_mem _ hj)
      refine ⟨hs.realizations_compatible (hV i List.mem_cons_self) hCV.1, ?_⟩
      rw [hs.pairing4 (hV i List.mem_cons_self) hCV.1, hCV.2, List.map_cons, List.sum_cons]
    · refine EquivariantFiltrationPair.IsExtremal.sum2 hM hs ?_ (hListCondition i List.mem_cons_self)
        (hU (fun j hj k hk => hUniformExists j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk))
          fun j hj => hListCondition j (List.mem_cons_of_mem _ hj))
      have hZYZero : pairing4 Z (Y i) = 0 := by
        rw [hCY.2]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        exact hUniformExists j (List.mem_cons_of_mem _ hj) i List.mem_cons_self fun h =>
            (List.nodup_cons.1 hl).1 (h ▸ hj)
      rw [EquivariantFiltrationPair.pairing4, inner_comm]
      exact hZYZero

theorem exists_combined [Fintype L] (hM : M.mass2 = 1) (X₀ : EquivariantFiltrationPair a) (Y : L → EquivariantFiltrationPair a)
    (hc : ∀ i j, Compatible3 (Y i) (Y j)) : ∃ Z : EquivariantFiltrationPair a,
        (∀ d, Z.F d = coneSum Finset.univ fun i => (Y i).F d) ∧
      (∀ φ, Z.H φ = coneSum Finset.univ fun i => (Y i).H φ) ∧
      (∀ V, (∀ i, Compatible3 (Y i) V) → Compatible3 Z V ∧ pairing4 Z V = ∑ i, pairing4 (Y i) V) ∧
      ((∀ i j, i ≠ j → pairing4 (Y i) (Y j) = 0) → (∀ i, (Y i).IsExtremal) → Z.IsExtremal) := by
  classical
  obtain ⟨Z, hF, hH, hC, hU⟩ := exists_foldr_box hM X₀ Y hc Finset.univ.toList
      (Finset.nodup_toList _)
  refine ⟨Z, hF, hH, fun V hV => ?_, fun hUniformExists hListCondition => hU (fun i _ j _ hij => hUniformExists i j hij)
      fun i _ => hListCondition i⟩
  obtain ⟨h1, h2⟩ := hC V fun i _ => hV i
  exact ⟨h1, h2.trans (Finset.sum_map_toList _ _)⟩

end AuxiliaryTheory.PrimeCoordinates.LogCircle
