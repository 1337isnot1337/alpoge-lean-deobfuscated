/- Reading edition
Describes fibres of the frame coordinate over constants and grid point sets as finite
unions of fibres, and shows fibre sums, profile moments and grid sets commute with
specialization.
-/

import P.SurfaceInequalities.U.UltraproductTransferInterface
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers.FibreSumTransfer

open ValuedFunctionFields Filter
open scoped Classical

section One

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K]

omit [IsCurveFunctionField k K] in
theorem frame_sub_const_ne_zero (X : Frame k K) (c : k) : X.x - algebraMap k K c ≠ 0 := by
  intro h
  have h1 := congrArg X.D h
  rw [map_sub, X.hD, Derivation.map_algebraMap, map_zero, sub_zero] at h1
  exact one_ne_zero h1

def coordinateFiber2 (X : Frame k K) (c : k) : Set (Place5 k K) := {y | y.OrderAtLeast3 1 (X.x - algebraMap k K c)}

theorem coordinate_fiber_finite (hL : FunctionFieldInputs) (X : Frame k K) (c : k) : (coordinateFiber2 X c).Finite :=
  (hL.finiteSupport2 k K _ (frame_sub_const_ne_zero X c)).subset fun P hP => by
    have h1 := (P.upperTail_iff_of_ne_zero (frame_sub_const_ne_zero X c)).mp hP
    show P.order3 (X.x - algebraMap k K c) ≠ 0
    omega

omit [IsCurveFunctionField k K] in
theorem placeLogSum_eq_finsum (X : Frame k K) (c : k) (ψ : Place5 k K → k) : fiberSum X c ψ = ∑ᶠ y ∈ coordinateFiber2 X c, ψ y := rfl

theorem mem_fibre_iff (hL : FunctionFieldInputs) (X : Frame k K) (c : k) (P : Place5 k K) :
    P ∈ coordinateFiber2 X c ↔ P.OrderAtLeast3 0 X.x ∧ P.val X.x = c := by
  constructor
  · intro h
    refine ⟨?_, P.val_eq_measure hL.existence3 hL.dualSpan hL.valZero hL.valMul h⟩
    have h1 := hL.dualSpan k K P 0 _ _ (P.bounded_mono232 (by norm_num) h) (P.ordGe_zero_algebraMap hL.valZero c)
    rwa [sub_add_cancel] at h1
  · rintro ⟨h0, hWitness⟩
    have h1 := P.sub_val_upperTail hL.valMul h0
    rwa [hWitness] at h1

variable {s : ℕ}

def progressionValue (b : Fin s → k) {L : ℕ} (p : Fin s × Fin s × Fin (L + 1)) : k :=
  b p.1 + ((p.2.2 : ℕ) : k) * (b p.2.1 - b p.1)

def progressionFiber (X : Frame k K) (b : Fin s → k) {L : ℕ} (p : Fin s × Fin s × Fin (L + 1)) : Set (Place5 k K) :=
  if progressionValue b p ∈ Set.range b then ∅ else coordinateFiber2 X (progressionValue b p)

theorem grid_set_eq_iUnion (hL : FunctionFieldInputs) (X : Frame k K) (b : Fin s → k) (L : ℕ) :
    progressionPlaces X b L = ⋃ p : Fin s × Fin s × Fin (L + 1), progressionFiber X b p := by
  ext P
  simp only [progressionPlaces, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨h0, hnr, a, j, l, hl, hWitness⟩
    have hp : progressionValue b ((a, j, ⟨l, by omega⟩) : Fin s × Fin s × Fin (L + 1)) = P.val X.x := by
      simp [progressionValue, hWitness]
    refine ⟨(a, j, ⟨l, by omega⟩), ?_⟩
    simp only [progressionFiber, hp ▸ hnr, ↓reduceIte]
    exact (mem_fibre_iff hL X _ P).mpr ⟨h0, hp.symm⟩
  · rintro ⟨p, hp⟩
    rw [progressionFiber] at hp
    split_ifs at hp with h
    · exact absurd hp (Set.notMem_empty _)
    · obtain ⟨h0, hWitness⟩ := (mem_fibre_iff hL X _ P).mp hp
      exact ⟨h0, hWitness ▸ h, p.1, p.2.1, p.2.2, by have := p.2.2.isLt; omega, by rw [hWitness]; rfl⟩

theorem progression_places_finite (hL : FunctionFieldInputs) (X : Frame k K) (b : Fin s → k) (L : ℕ) : (progressionPlaces X b L).Finite := by
  rw [grid_set_eq_iUnion hL]
  refine Set.finite_iUnion fun p => ?_
  rw [progressionFiber]
  split_ifs
  · exact Set.finite_empty
  · exact coordinate_fiber_finite hL X _

end One

section Auxiliary36

variable {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [IsCurveFunctionField k₀ F₀]
  [∀ i, IsCurveFunctionField k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} {X₀ : Frame k₀ F₀}
  {X : ∀ i, Frame k (F i)} {sp : ∀ i, Place5 k₀ F₀ → Place5 k (F i)}

theorem eventually_fibre_eq_image (hL : FunctionFieldInputs) (hUltraHom : EventuallyGeneratingHom U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (hSymplectic6 : PlaceSpecialization2 U φ Φ sp) (c : k₀) : ∀ᶠ i in U, coordinateFiber2 (X i) (φ i c) = sp i '' coordinateFiber2 X₀ c := by
  set f := X₀.x - algebraMap k₀ F₀ c with hF4
  have hfNe : f ≠ 0 := frame_sub_const_ne_zero X₀ c
  have hSpec := hL.finiteSupport2 k₀ F₀ f hfNe
  have hf : ∀ᶠ i in U, Φ i f = (X i).x - algebraMap k (F i) (φ i c) := by
    filter_upwards [hUltraHom.hom.sub2 X₀.x (algebraMap k₀ F₀ c), hx, hUltraHom.comm c] with i h1 h2 h3
    rw [h1, h2, h3]
  have h1 : ∀ᶠ i in U, ∀ P ∈ {P : Place5 k₀ F₀ | P.order3 f ≠ 0}, ((sp i P).OrderAtLeast3 1 (Φ i f) ↔ P.OrderAtLeast3 1 f) :=
    (eventually_all_finite hSpec).mpr fun P _ => hSymplectic6.ge P 1 f
  filter_upwards [hf, h1, hSymplectic6.map_inl3 f, hUltraHom.hom.eventually_ne_zero2 hfNe] with i hfi hMemIff28 hSurj29 hNonzero
  ext Q
  simp only [coordinateFiber2, Set.mem_ofPred_eq, Set.mem_image]
  rw [← hfi, ← hF4]
  constructor
  · intro hQ
    have hQIff := (Q.upperTail_iff_of_ne_zero hNonzero).mp hQ
    obtain ⟨P, hP, rfl⟩ := hSurj29 Q (by omega)
    exact ⟨P, (hMemIff28 P hP).mp hQ, rfl⟩
  · rintro ⟨P, hP, rfl⟩
    have hP1 := (P.upperTail_iff_of_ne_zero hfNe).mp hP
    exact (hMemIff28 P (show P.order3 f ≠ 0 by omega)).mpr hP

omit [IsCurveFunctionField k₀ F₀] [∀ i, IsCurveFunctionField k (F i)] in
theorem eventually_injOn_finite (hSymplectic6 : PlaceSpecialization2 U φ Φ sp) {S : Set (Place5 k₀ F₀)} (hS : S.Finite) :
    ∀ᶠ i in U, Set.InjOn (sp i) S := by
  have h : ∀ᶠ i in U, ∀ P ∈ S, ∀ P' ∈ S, P ≠ P' → sp i P ≠ sp i P' :=
    (eventually_all_finite hS).mpr fun P _ => (eventually_all_finite hS).mpr fun P' _ => by
      by_cases h : P = P'
      · exact .of_forall fun _ h' => absurd h h'
      · exact (hSymplectic6.inj P P' h).mono fun _ hi _ => hi
  filter_upwards [h] with i hi P hP P' hP' he
  by_contra hNonzero
  exact hi P hP P' hP' hNonzero he

theorem eventually_fibreSum_transfer (hL : FunctionFieldInputs) (hUltraHom : EventuallyGeneratingHom U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (hSymplectic6 : PlaceSpecialization2 U φ Φ sp) (c : k₀) (valueMap4 : Place5 k₀ F₀ → k₀) (ψ : ∀ i, Place5 k (F i) → k)
    (hψ : ∀ P, ∀ᶠ i in U, ψ i (sp i P) = φ i (valueMap4 P)) :
    ∀ᶠ i in U, fiberSum (X i) (φ i c) (ψ i) = φ i (fiberSum X₀ c valueMap4) := by
  have hS := coordinate_fiber_finite hL X₀ c
  filter_upwards [eventually_fibre_eq_image hL hUltraHom hx hSymplectic6 c, eventually_injOn_finite hSymplectic6 hS,
    (eventually_all_finite hS).mpr fun P _ => hψ P, hUltraHom.const.sum2 hS.toFinset valueMap4] with i h1 h2 h3 h4
  rw [placeLogSum_eq_finsum, placeLogSum_eq_finsum, h1, finsum_mem_image h2, finsum_mem_eq_finite_toFinset_sum _ hS,
    finsum_mem_eq_finite_toFinset_sum _ hS, h4]
  exact Finset.sum_congr rfl fun P hP => h3 P (hS.mem_toFinset.mp hP)

theorem eventually_profileMoment_transfer (hL : FunctionFieldInputs) (hUltraHom : EventuallyGeneratingHom U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (hSymplectic6 : PlaceSpecialization2 U φ Φ sp) (z : Fin 2 → F₀) (J : ℕ × ℕ × ℕ) (f : F₀) :
    ∀ᶠ i in U, weightedFiberMoment (X i) (fun j => Φ i (z j)) J (Φ i f) = φ i (weightedFiberMoment X₀ z J f) := by
  have hψ : ∀ P, ∀ᶠ i in U, (sp i P).val (Φ i f) * (sp i P).val (Φ i (z 0)) ^ J.2.1 *
      (sp i P).val (Φ i (z 1)) ^ J.2.2 = φ i (P.val f * P.val (z 0) ^ J.2.1 * P.val (z 1) ^ J.2.2) := by
    intro P
    filter_upwards [hSymplectic6.val P f, hSymplectic6.val P (z 0), hSymplectic6.val P (z 1),
      hUltraHom.const.mul (P.val f * P.val (z 0) ^ J.2.1) (P.val (z 1) ^ J.2.2),
      hUltraHom.const.mul (P.val f) (P.val (z 0) ^ J.2.1), hUltraHom.const.pow (P.val (z 0)) J.2.1,
      hUltraHom.const.pow (P.val (z 1)) J.2.2] with i h1 h2 h3 h4 h5 hCoordEq33 h7
    rw [h4, h5, hCoordEq33, h7, h1, h2, h3]
  filter_upwards [eventually_fibreSum_transfer hL hUltraHom hx hSymplectic6 (J.1 : k₀)
    (fun P => P.val f * P.val (z 0) ^ J.2.1 * P.val (z 1) ^ J.2.2)
    (fun i Q => Q.val (Φ i f) * Q.val (Φ i (z 0)) ^ J.2.1 * Q.val (Φ i (z 1)) ^ J.2.2) hψ, hUltraHom.const.natCast J.1] with i h1 h2
  simp only [weightedFiberMoment]
  rw [← h2]
  exact h1

theorem eventually_gridPiece_eq_image (hL : FunctionFieldInputs) (hUltraHom : EventuallyGeneratingHom U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (hSymplectic6 : PlaceSpecialization2 U φ Φ sp) {s : ℕ} (b : Fin s → k₀) {L : ℕ} (p : Fin s × Fin s × Fin (L + 1)) :
    ∀ᶠ i in U, progressionFiber (X i) (fun j => φ i (b j)) p = sp i '' progressionFiber X₀ b p := by
  have ht : ∀ᶠ i in U, progressionValue (fun j => φ i (b j)) p = φ i (progressionValue b p) := by
    filter_upwards [hUltraHom.const.add (b p.1) (((p.2.2 : ℕ) : k₀) * (b p.2.1 - b p.1)),
      hUltraHom.const.mul ((p.2.2 : ℕ) : k₀) (b p.2.1 - b p.1), hUltraHom.const.sub2 (b p.2.1) (b p.1),
      hUltraHom.const.natCast (p.2.2 : ℕ)] with i h1 h2 h3 h4
    rw [progressionValue, progressionValue, h1, h2, h3, h4]
  by_cases hr : progressionValue b p ∈ Set.range b
  · obtain ⟨m, hm⟩ := hr
    filter_upwards [ht] with i hi
    have h1 : progressionValue (fun j => φ i (b j)) p ∈ Set.range fun j => φ i (b j) := ⟨m, by rw [hi]; show φ i (b m) = _; rw [hm]⟩
    have h2 : progressionValue b p ∈ Set.range b := ⟨m, hm⟩
    simp only [progressionFiber, h1, h2, ↓reduceIte, Set.image_empty]
  · have hNonzero : ∀ᶠ i in U, ∀ m, φ i (b m) ≠ φ i (progressionValue b p) :=
      eventually_all.mpr fun m => hUltraHom.const.eventually_ne2 fun h => hr ⟨m, h⟩
    filter_upwards [ht, hNonzero, eventually_fibre_eq_image hL hUltraHom hx hSymplectic6 (progressionValue b p)] with i h1 h2 h3
    have h4 : progressionValue (fun j => φ i (b j)) p ∉ Set.range fun j => φ i (b j) := by
      rintro ⟨m, hm⟩
      exact h2 m (hm.trans h1)
    simp only [progressionFiber, h4, hr, ↓reduceIte]
    rw [h1, h3]

theorem eventually_grid_set_eq_image (hL : FunctionFieldInputs) (hUltraHom : EventuallyGeneratingHom U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (hSymplectic6 : PlaceSpecialization2 U φ Φ sp) {s : ℕ} (b : Fin s → k₀) (L : ℕ) :
    ∀ᶠ i in U, progressionPlaces (X i) (fun j => φ i (b j)) L = sp i '' progressionPlaces X₀ b L := by
  filter_upwards [eventually_all.mpr fun p => eventually_gridPiece_eq_image hL hUltraHom hx hSymplectic6 b (L := L) p] with i hi
  rw [grid_set_eq_iUnion hL, grid_set_eq_iUnion hL, Set.image_iUnion]
  exact Set.iUnion_congr hi

end Auxiliary36

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers.FibreSumTransfer

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers

open ValuedFunctionFields FibreSumTransfer

theorem place_sum_step : PlaceSumStep := by
  intro hL I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hUltraHom X₀ X sp hx hSymplectic6
  exact ⟨fun c valueMap4 ψ hψ => eventually_fibreSum_transfer hL hUltraHom hx hSymplectic6 c valueMap4 ψ hψ, fun z J f => eventually_profileMoment_transfer hL hUltraHom hx hSymplectic6 z J f,
    fun s b L => ⟨progression_places_finite hL X₀ b L, eventually_grid_set_eq_image hL hUltraHom hx hSymplectic6 b L⟩⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers
