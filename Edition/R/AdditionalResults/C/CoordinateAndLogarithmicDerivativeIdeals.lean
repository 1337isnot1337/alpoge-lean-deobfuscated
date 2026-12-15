/- Reading edition
Describes logarithmic derivations along a coordinate hyperplane and bounds iterated
derivative ideals by sums of logarithmic derivatives of iterated coordinate derivative
ideals.
-/

import Mathlib
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.D.DerivativeIdealsOfCommutativeAlgebras
import R.AdditionalResults.L.LogarithmicDerivativeIdeals
import R.AdditionalResults.C.CommutingDerivationsAndIdealOrders

namespace SchemeGeometry

namespace CoordinateDerivations2

variable (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]
  [Algebra (MvPolynomial ι k) S] [Algebra k S] [IsScalarTower k (MvPolynomial ι k) S]
  [Algebra.FormallyEtale (MvPolynomial ι k) S]

theorem coord_smul_partial_preserves (h : ι) :
    coord2 k ι S h • partialDerivation2 k ι S h ∈
      preservingDerivations k (Ideal.span ({coord2 k ι S h} : Set S)) :=
  smul_mem_preservingDerivations k (Ideal.span ({coord2 k ι S h} : Set S))
    (Ideal.mem_span_singleton_self (coord2 k ι S h)) (partialDerivation2 k ι S h)

theorem partial_preserves_of_ne {i h : ι} (hNe55 : i ≠ h) :
    partialDerivation2 k ι S i ∈ preservingDerivations k (Ideal.span ({coord2 k ι S h} : Set S)) := by
  rw [mem_preservingDerivations_span_singleton, partial_derivation_coord_of_ne k ι S i h hNe55]
  exact Submodule.zero_mem _

theorem coord_mul_partial_mem_log_deriv (h : ι) (J : Ideal S) {g : S} (hg : g ∈ J) :
    coord2 k ι S h * partialDerivation2 k ι S h g ∈
      logDerivIdeal k (Ideal.span ({coord2 k ι S h} : Set S)) J := by
  have hmem := deriv_mem_logDerivIdeal k (Ideal.span ({coord2 k ι S h} : Set S)) J
    (coord2 k ι S h • partialDerivation2 k ι S h)
    (coord_smul_partial_preserves k ι S h) hg
  simpa [smul_eq_mul] using hmem

theorem partial_mem_log_deriv_of_ne {i h : ι} (hNe55 : i ≠ h) (J : Ideal S) {g : S}
    (hg : g ∈ J) :
    partialDerivation2 k ι S i g ∈ logDerivIdeal k (Ideal.span ({coord2 k ι S h} : Set S)) J :=
  deriv_mem_logDerivIdeal k (Ideal.span ({coord2 k ι S h} : Set S)) J
    (partialDerivation2 k ι S i) (partial_preserves_of_ne k ι S hNe55) hg

def partialDerivIdeal (h : ι) (J : Ideal S) : Ideal S :=
  J ⊔ Ideal.span {x : S | ∃ g ∈ J, partialDerivation2 k ι S h g = x}

private theorem partial_deriv_ideal_def (h : ι) (J : Ideal S) :
    partialDerivIdeal k ι S h J =
      J ⊔ Ideal.span {x : S | ∃ g ∈ J, partialDerivation2 k ι S h g = x} := rfl

theorem le_partial_deriv_ideal (h : ι) (J : Ideal S) : J ≤ partialDerivIdeal k ι S h J := by
  rw [partial_deriv_ideal_def]
  exact le_sup_left

theorem partial_mem_partial_deriv_ideal (h : ι) (J : Ideal S) {g : S} (hg : g ∈ J) :
    partialDerivation2 k ι S h g ∈ partialDerivIdeal k ι S h J := by
  rw [partial_deriv_ideal_def]
  exact Submodule.mem_sup_right (Ideal.subset_span ⟨g, hg, rfl⟩)

theorem partial_deriv_ideal_le_iff (h : ι) (J K : Ideal S) :
    partialDerivIdeal k ι S h J ≤ K ↔ J ≤ K ∧ ∀ g ∈ J, partialDerivation2 k ι S h g ∈ K := by
  rw [partial_deriv_ideal_def, sup_le_iff, Ideal.span_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun g hg => h2 ⟨g, hg, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro x hx
    obtain ⟨g, hg, rfl⟩ := hx
    exact h2 g hg

theorem partial_deriv_ideal_le (h : ι) {J K : Ideal S} (hJK : J ≤ K)
    (hD : ∀ g ∈ J, partialDerivation2 k ι S h g ∈ K) : partialDerivIdeal k ι S h J ≤ K :=
  (partial_deriv_ideal_le_iff k ι S h J K).mpr ⟨hJK, hD⟩

theorem monotone_partial_deriv_ideal (h : ι) : Monotone (partialDerivIdeal k ι S h) := by
  intro I J hIJ
  rw [partial_deriv_ideal_le_iff]
  refine ⟨hIJ.trans (le_partial_deriv_ideal k ι S h J), fun g hg => ?_⟩
  exact partial_mem_partial_deriv_ideal k ι S h J (hIJ hg)

theorem partial_deriv_ideal_mono (h : ι) {I J : Ideal S} (hIJ : I ≤ J) :
    partialDerivIdeal k ι S h I ≤ partialDerivIdeal k ι S h J :=
  monotone_partial_deriv_ideal k ι S h hIJ

theorem partial_deriv_ideal_le_deriv_ideal (h : ι) (J : Ideal S) :
    partialDerivIdeal k ι S h J ≤ derivIdeal k J := by
  rw [partial_deriv_ideal_le_iff]
  refine ⟨le_derivIdeal k J, fun g hg => ?_⟩
  exact deriv_mem_derivIdeal k J (partialDerivation2 k ι S h) hg

theorem partial_mem_of_mem_span (h : ι) {G : Set S} {T : Ideal S}
    (hSpanLe19 : Ideal.span G ≤ T) (hG : ∀ g ∈ G, partialDerivation2 k ι S h g ∈ T)
    {g : S} (hg : g ∈ Ideal.span G) : partialDerivation2 k ι S h g ∈ T :=
  deriv_mem_of_mem_span (partialDerivation2 k ι S h) hSpanLe19 hG hg

def iteratedPartialDerivIdeal (h : ι) : ℕ → Ideal S → Ideal S
  | 0, J => J
  | l + 1, J => partialDerivIdeal k ι S h (iteratedPartialDerivIdeal h l J)

theorem iterated_partial_deriv_ideal_zero (h : ι) (J : Ideal S) :
    iteratedPartialDerivIdeal k ι S h 0 J = J := rfl

theorem iterated_partial_deriv_ideal_succ (h : ι) (l : ℕ) (J : Ideal S) :
    iteratedPartialDerivIdeal k ι S h (l + 1) J =
      partialDerivIdeal k ι S h (iteratedPartialDerivIdeal k ι S h l J) := rfl

theorem iterated_partial_deriv_ideal_one (h : ι) (J : Ideal S) :
    iteratedPartialDerivIdeal k ι S h 1 J = partialDerivIdeal k ι S h J := rfl

theorem le_iterated_partial_deriv_ideal (h : ι) (l : ℕ) (J : Ideal S) :
    J ≤ iteratedPartialDerivIdeal k ι S h l J := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
      rw [iterated_partial_deriv_ideal_succ]
      exact ih.trans (le_partial_deriv_ideal k ι S h _)

theorem monotone_iterated_partial_deriv_ideal (h : ι) (l : ℕ) :
    Monotone (iteratedPartialDerivIdeal k ι S h l) := by
  induction l with
  | zero =>
      intro I J hIJ
      exact hIJ
  | succ l ih =>
      intro I J hIJ
      rw [iterated_partial_deriv_ideal_succ, iterated_partial_deriv_ideal_succ]
      exact monotone_partial_deriv_ideal k ι S h (ih hIJ)

theorem iterated_partial_le_succ (h : ι) (l : ℕ) (J : Ideal S) :
    iteratedPartialDerivIdeal k ι S h l J ≤ iteratedPartialDerivIdeal k ι S h (l + 1) J := by
  rw [iterated_partial_deriv_ideal_succ]
  exact le_partial_deriv_ideal k ι S h _

theorem iterated_partial_deriv_ideal_add (h : ι) (l m : ℕ) (J : Ideal S) :
    iteratedPartialDerivIdeal k ι S h (l + m) J =
      iteratedPartialDerivIdeal k ι S h l (iteratedPartialDerivIdeal k ι S h m J) := by
  induction l with
  | zero => rw [Nat.zero_add, iterated_partial_deriv_ideal_zero]
  | succ l ih =>
      rw [Nat.succ_add, iterated_partial_deriv_ideal_succ, iterated_partial_deriv_ideal_succ, ih]

theorem iterated_partial_mono_order (h : ι) {l l' : ℕ} (hl : l ≤ l') (J : Ideal S) :
    iteratedPartialDerivIdeal k ι S h l J ≤ iteratedPartialDerivIdeal k ι S h l' J := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_comm l d, iterated_partial_deriv_ideal_add]
  exact le_iterated_partial_deriv_ideal k ι S h d _

theorem iterated_partial_le_iterated_deriv (h : ι) (l : ℕ) (J : Ideal S) :
    iteratedPartialDerivIdeal k ι S h l J ≤ iteratedDerivIdeal k l J := by
  induction l with
  | zero => rw [iterated_partial_deriv_ideal_zero, iteratedDerivIdeal_zero]
  | succ l ih =>
      rw [iterated_partial_deriv_ideal_succ, iteratedDerivIdeal_succ]
      exact (partial_deriv_ideal_le_deriv_ideal k ι S h _).trans (derivIdeal_monotone k ih)

private def derivationEvalAddHom (g : S) : Derivation k S S →+ S where
  toFun D := D g
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
  [Algebra.FormallyEtale (MvPolynomial ι k) S] in
private theorem sum_derivation_apply17 (s : Finset ι) (f : ι → Derivation k S S) (g : S) :
    (∑ i ∈ s, f i) g = ∑ i ∈ s, f i g :=
  map_sum (derivationEvalAddHom k S g) f s

theorem derivation_eq_sum_coord_partials [Fintype ι] (D : Derivation k S S) (g : S) :
    D g = ∑ i, D (coord2 k ι S i) * partialDerivation2 k ι S i g := by
  have h1 : D g = (∑ i, D (coord2 k ι S i) • partialDerivation2 k ι S i : Derivation k S S) g :=
    congrArg (fun E : Derivation k S S => E g) (derivation_eq_sum_partials k ι S D)
  have h2 : (∑ i, D (coord2 k ι S i) • partialDerivation2 k ι S i : Derivation k S S) g
      = ∑ i, D (coord2 k ι S i) * partialDerivation2 k ι S i g :=
    sum_derivation_apply17 k ι S Finset.univ (fun i => D (coord2 k ι S i) • partialDerivation2 k ι S i) g
  exact h1.trans h2

private theorem deriv_le_log_sup_partial [Fintype ι] (h : ι) (I : Ideal S) :
    derivIdeal k I ≤
      logDerivIdeal k (Ideal.span ({coord2 k ι S h} : Set S)) I ⊔ partialDerivIdeal k ι S h I := by
  rw [derivIdeal_le_iff]
  refine ⟨(le_logDerivIdeal k (Ideal.span ({coord2 k ι S h} : Set S)) I).trans le_sup_left, ?_⟩
  intro D g hg
  rw [derivation_eq_sum_coord_partials k ι S D g]
  refine Ideal.sum_mem _ ?_
  intro i _
  by_cases hi : i = h
  · rw [hi]
    exact Submodule.mem_sup_right
      (Ideal.mul_mem_left _ _ (partial_mem_partial_deriv_ideal k ι S h I hg))
  · exact Submodule.mem_sup_left
      (Ideal.mul_mem_left _ _ (partial_mem_log_deriv_of_ne k ι S hi I hg))

private def partialPreimageIdeal (h : ι) (K : Ideal S) : Ideal S where
  carrier := {g : S | g ∈ K ∧ partialDerivation2 k ι S h g ∈ K}
  add_mem' := by
    intro a b ha hb
    obtain ⟨haFirst, haSecond⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨Submodule.add_mem K haFirst hb1, ?_⟩
    rw [map_add]
    exact Submodule.add_mem K haSecond hb2
  zero_mem' := by
    refine ⟨Submodule.zero_mem K, ?_⟩
    rw [map_zero]
    exact Submodule.zero_mem K
  smul_mem' := by
    intro c x hx
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨Ideal.mul_mem_left K c hx1, ?_⟩
    have hl : partialDerivation2 k ι S h (c * x)
        = c * partialDerivation2 k ι S h x + x * partialDerivation2 k ι S h c := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    show partialDerivation2 k ι S h (c * x) ∈ K
    rw [hl]
    exact Submodule.add_mem K (Ideal.mul_mem_left K c hx2) (Ideal.mul_mem_right _ K hx1)

private theorem mem_partial_preimage_ideal (h : ι) (K : Ideal S) (g : S) :
    g ∈ partialPreimageIdeal k ι S h K ↔ g ∈ K ∧ partialDerivation2 k ι S h g ∈ K := Iff.rfl

private theorem partial_log_le_log_partial [Fintype ι] [DecidableEq ι] (h : ι) (I : Ideal S) :
    partialDerivIdeal k ι S h
        (logDerivIdeal k (Ideal.span ({coord2 k ι S h} : Set S)) I) ≤
      logDerivIdeal k (Ideal.span ({coord2 k ι S h} : Set S)) (partialDerivIdeal k ι S h I) := by
  have key : logDerivIdeal k (Ideal.span ({coord2 k ι S h} : Set S)) I ≤
      partialPreimageIdeal k ι S h
        (logDerivIdeal k (Ideal.span ({coord2 k ι S h} : Set S))
          (partialDerivIdeal k ι S h I)) := by
    rw [logDerivIdeal_le_iff]
    constructor
    · intro g hg
      rw [mem_partial_preimage_ideal]
      refine ⟨?_, ?_⟩
      · exact le_logDerivIdeal k _ _ (le_partial_deriv_ideal k ι S h I hg)
      · exact le_logDerivIdeal k _ _ (partial_mem_partial_deriv_ideal k ι S h I hg)
    · intro D hD y hy
      rw [mem_partial_preimage_ideal]
      have hDCoordMem : D (coord2 k ι S h) ∈ Ideal.span ({coord2 k ι S h} : Set S) :=
        (mem_preservingDerivations_span_singleton k (coord2 k ι S h) D).mp hD
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hDCoordMem
      refine ⟨?_, ?_⟩
      · exact logDerivIdeal_monotone k _ (le_partial_deriv_ideal k ι S h I)
          (deriv_mem_logDerivIdeal k _ I D hD hy)
      · rw [derivation_eq_sum_coord_partials k ι S D y]
        rw [map_sum]
        refine Ideal.sum_mem _ ?_
        intro i _
        rw [Derivation.leibniz]
        refine Submodule.add_mem _ ?_ ?_
        · by_cases hi : i = h
          · rw [hi, smul_eq_mul, ← hc, mul_assoc]
            refine Ideal.mul_mem_left _ _ ?_
            exact coord_mul_partial_mem_log_deriv k ι S h
              (partialDerivIdeal k ι S h I)
              (partial_mem_partial_deriv_ideal k ι S h I hy)
          · rw [smul_eq_mul, etale_coordinate_derivations_commute k ι S h i y]
            refine Ideal.mul_mem_left _ _ ?_
            exact partial_mem_log_deriv_of_ne k ι S hi
              (partialDerivIdeal k ι S h I)
              (partial_mem_partial_deriv_ideal k ι S h I hy)
        · by_cases hi : i = h
          · rw [hi, smul_eq_mul]
            refine Ideal.mul_mem_right _ _ ?_
            exact le_logDerivIdeal k _ _ (partial_mem_partial_deriv_ideal k ι S h I hy)
          · rw [smul_eq_mul]
            refine Ideal.mul_mem_right _ _ ?_
            exact logDerivIdeal_monotone k _ (le_partial_deriv_ideal k ι S h I)
              (partial_mem_log_deriv_of_ne k ι S hi I hy)
  refine partial_deriv_ideal_le k ι S h ?_ ?_
  · intro g hg
    exact ((mem_partial_preimage_ideal k ι S h _ g).mp (key hg)).1
  · intro g hg
    exact ((mem_partial_preimage_ideal k ι S h _ g).mp (key hg)).2

private theorem partial_iterated_log_le_log_partial [Fintype ι] [DecidableEq ι] (h : ι) (m : ℕ)
    (I : Ideal S) :
    partialDerivIdeal k ι S h
        (iteratedLogDerivIdeal k (Ideal.span ({coord2 k ι S h} : Set S)) m I) ≤
      iteratedLogDerivIdeal k (Ideal.span ({coord2 k ι S h} : Set S)) m
        (partialDerivIdeal k ι S h I) := by
  induction m with
  | zero => exact le_of_eq (by simp only [iteratedLogDerivIdeal_zero])
  | succ m ih =>
      rw [iteratedLogDerivIdeal_succ, iteratedLogDerivIdeal_succ]
      exact (partial_log_le_log_partial k ι S h _).trans (logDerivIdeal_monotone k _ ih)

theorem iterated_deriv_le_sup_log_partial [Fintype ι] [DecidableEq ι]
    (h : ι) (n : ℕ) (J : Ideal S) :
    iteratedDerivIdeal k n J ≤
      ⨆ l, ⨆ _ : l ≤ n,
        iteratedLogDerivIdeal k (Ideal.span ({coord2 k ι S h} : Set S)) (n - l)
          (iteratedPartialDerivIdeal k ι S h l J) := by
  induction n with
  | zero =>
      rw [iteratedDerivIdeal_zero]
      exact le_iSup₂ (f := fun m (_ : m ≤ 0) =>
        iteratedLogDerivIdeal k (Ideal.span ({coord2 k ι S h} : Set S)) (0 - m)
          (iteratedPartialDerivIdeal k ι S h m J)) 0 le_rfl
  | succ n ih =>
      rw [iteratedDerivIdeal_succ]
      refine le_trans (derivIdeal_monotone k ih) ?_
      refine le_trans (derivIdeal_iSup_le k _) ?_
      refine iSup_le fun l => ?_
      refine le_trans (derivIdeal_iSup_le k _) ?_
      refine iSup_le fun hl => ?_
      refine le_trans (deriv_le_log_sup_partial k ι S h _) ?_
      refine sup_le ?_ ?_
      · rw [← iteratedLogDerivIdeal_succ, show n - l + 1 = n + 1 - l from by omega]
        exact le_iSup₂ (f := fun m (_ : m ≤ n + 1) =>
          iteratedLogDerivIdeal k (Ideal.span ({coord2 k ι S h} : Set S)) (n + 1 - m)
            (iteratedPartialDerivIdeal k ι S h m J)) l (by omega)
      · refine le_trans (partial_iterated_log_le_log_partial k ι S h (n - l) _) ?_
        rw [← iterated_partial_deriv_ideal_succ, show n - l = n + 1 - (l + 1) from by omega]
        exact le_iSup₂ (f := fun m (_ : m ≤ n + 1) =>
          iteratedLogDerivIdeal k (Ideal.span ({coord2 k ι S h} : Set S)) (n + 1 - m)
            (iteratedPartialDerivIdeal k ι S h m J)) (l + 1) (by omega)

theorem preserving_derivations_eq_coord_span [Fintype ι] (h : ι) :
    preservingDerivations k (Ideal.span ({coord2 k ι S h} : Set S)) =
      Submodule.span S
        (insert (coord2 k ι S h • partialDerivation2 k ι S h)
          ((fun i => partialDerivation2 k ι S i) '' {i : ι | i ≠ h})) := by
  refine le_antisymm ?_ ?_
  · intro D hD
    rw [mem_preservingDerivations_span_singleton] at hD
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hD
    rw [derivation_eq_sum_partials k ι S D]
    refine Submodule.sum_mem _ ?_
    intro i _
    by_cases hi : i = h
    · rw [hi, ← hc, mul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩))
  · rw [Submodule.span_le]
    rintro D (rfl | ⟨i, hi, rfl⟩)
    · exact coord_smul_partial_preserves k ι S h
    · exact partial_preserves_of_ne k ι S hi

theorem log_deriv_ideal_le_iff_partials [Fintype ι] (h : ι) (J K : Ideal S) :
    logDerivIdeal k (Ideal.span ({coord2 k ι S h} : Set S)) J ≤ K ↔
      J ≤ K ∧ (∀ g ∈ J, coord2 k ι S h * partialDerivation2 k ι S h g ∈ K) ∧
        ∀ i : ι, i ≠ h → ∀ g ∈ J, partialDerivation2 k ι S i g ∈ K := by
  constructor
  · intro hle
    refine ⟨(le_logDerivIdeal k (Ideal.span ({coord2 k ι S h} : Set S)) J).trans hle, ?_, ?_⟩
    · intro g hg
      exact hle (coord_mul_partial_mem_log_deriv k ι S h J hg)
    · intro i hi g hg
      exact hle (partial_mem_log_deriv_of_ne k ι S hi J hg)
  · rintro ⟨h1, h2, h3⟩
    rw [logDerivIdeal_le_iff]
    refine ⟨h1, ?_⟩
    intro D hD g hg
    rw [mem_preservingDerivations_span_singleton] at hD
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hD
    rw [derivation_eq_sum_coord_partials k ι S D g]
    refine Ideal.sum_mem _ ?_
    intro i _
    by_cases hi : i = h
    · rw [hi, ← hc, mul_assoc]
      exact Ideal.mul_mem_left _ _ (h2 g hg)
    · exact Ideal.mul_mem_left _ _ (h3 i hi g hg)

theorem log_deriv_ideal_eq_sup_partials [Fintype ι] (h : ι) (J : Ideal S) :
    logDerivIdeal k (Ideal.span ({coord2 k ι S h} : Set S)) J =
      J ⊔ Ideal.span {x : S | ∃ g ∈ J, coord2 k ι S h * partialDerivation2 k ι S h g = x} ⊔
        ⨆ i : {i : ι // i ≠ h}, Ideal.span {x : S | ∃ g ∈ J, partialDerivation2 k ι S i.1 g = x} := by
  refine le_antisymm ?_ ?_
  · rw [log_deriv_ideal_le_iff_partials]
    refine ⟨?_, ?_, ?_⟩
    · exact le_sup_of_le_left le_sup_left
    · intro g hg
      exact Submodule.mem_sup_left (Submodule.mem_sup_right (Ideal.subset_span ⟨g, hg, rfl⟩))
    · intro i hi g hg
      refine Submodule.mem_sup_right ?_
      exact le_iSup (fun j : {j : ι // j ≠ h} =>
          Ideal.span {x : S | ∃ g ∈ J, partialDerivation2 k ι S j.1 g = x}) ⟨i, hi⟩
        (Ideal.subset_span ⟨g, hg, rfl⟩)
  · refine sup_le (sup_le (le_logDerivIdeal k _ J) ?_) ?_
    · rw [Ideal.span_le]
      rintro x ⟨g, hg, rfl⟩
      exact coord_mul_partial_mem_log_deriv k ι S h J hg
    · refine iSup_le ?_
      rintro ⟨i, hi⟩
      rw [Ideal.span_le]
      rintro x ⟨g, hg, rfl⟩
      exact partial_mem_log_deriv_of_ne k ι S hi J hg

theorem log_deriv_ideal_eq_span_partials [Fintype ι] (h : ι) (J : Ideal S) :
    logDerivIdeal k (Ideal.span ({coord2 k ι S h} : Set S)) J =
      Ideal.span ((J : Set S) ∪
        {x : S | ∃ g ∈ J, coord2 k ι S h * partialDerivation2 k ι S h g = x} ∪
        {x : S | ∃ i : ι, i ≠ h ∧ ∃ g ∈ J, partialDerivation2 k ι S i g = x}) := by
  refine le_antisymm ?_ ?_
  · rw [log_deriv_ideal_le_iff_partials]
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      exact Ideal.subset_span (Or.inl (Or.inl hg))
    · intro g hg
      exact Ideal.subset_span (Or.inl (Or.inr ⟨g, hg, rfl⟩))
    · intro i hi g hg
      exact Ideal.subset_span (Or.inr ⟨i, hi, g, hg, rfl⟩)
  · rw [Ideal.span_le]
    rintro x ((hx | ⟨g, hg, rfl⟩) | ⟨i, hi, g, hg, rfl⟩)
    · exact le_logDerivIdeal k (Ideal.span ({coord2 k ι S h} : Set S)) J hx
    · exact coord_mul_partial_mem_log_deriv k ι S h J hg
    · exact partial_mem_log_deriv_of_ne k ι S hi J hg

end CoordinateDerivations2

end SchemeGeometry
