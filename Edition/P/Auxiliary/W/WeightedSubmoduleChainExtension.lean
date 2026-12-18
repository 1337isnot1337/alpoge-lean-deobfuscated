/- Reading edition
Defines WeightedChain with prime-index sum X and score y, and extends chains across
one-coordinate splittings Split2. For productSub U with U j in A.basicSubs, proves X != ∞ and
X.toReal + y <= sum_j (a j * relativeDimension (U j) + binEntropy (relativeDimension (U j))).
-/

module

public import P.Auxiliary.F.FrobeniusLiftsAndPrimeDefects
public import P.Auxiliary.S.SplitSurjectionsOnPowerSubmodules
public import P.Auxiliary.T.TransportEntropyWithIdentityColumns

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace SplitMatrixActions
open ArithmeticModel

section OptionEquivalence
variable {ι ι' : Type} (e : Option ι' ≃ ι)

open Classical in
def someInclusionMatrix : Matrix ι ι' ℤ := fun k j => if k = e (some j) then 1 else 0
def extendVectorByOne (v : ι' → ℤ) : ι → ℤ := fun k => (e.symm k).elim 1 v
open Classical in
def noneProjectionMatrix : Matrix Unit ι ℤ := fun _ k => if k = e none then 1 else 0

theorem extendVectorByOne_none (v : ι' → ℤ) : extendVectorByOne e v (e none) = 1 := by simp [extendVectorByOne]
theorem extendVectorByOne_some (v : ι' → ℤ) (j : ι') : extendVectorByOne e v (e (some j)) = v j := by simp [extendVectorByOne]

variable [Fintype ι']
theorem someInclusion_mulVec_none (u : ι' → ℤ) : (someInclusionMatrix e).mulVec u (e none) = 0 := by
  simp [someInclusionMatrix, Matrix.mulVec, dotProduct]
theorem someInclusion_mulVec_some (u : ι' → ℤ) (j : ι') : (someInclusionMatrix e).mulVec u (e (some j)) = u j := by
  classical
  simp [someInclusionMatrix, Matrix.mulVec, dotProduct]

def prependExtendedColumn {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ) : Matrix ι (Fin (n + 1)) ℤ :=
  fun k => Fin.cons (extendVectorByOne e v k) fun i => (someInclusionMatrix e).mulVec (fun j => w j i) k

variable {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ)
theorem prependExtendedColumn_zero (k : ι) : prependExtendedColumn e v w k 0 = extendVectorByOne e v k := rfl
theorem prependExtendedColumn_succ (k : ι) (i : Fin n) :
    prependExtendedColumn e v w k i.succ = (someInclusionMatrix e).mulVec (fun j => w j i) k := rfl

theorem rowSupportSize_prepend_none : rowSupportSize (prependExtendedColumn e v w) (e none) = 1 := by
  simp [rowSupportSize, Fin.sum_univ_succ, prependExtendedColumn_zero, prependExtendedColumn_succ, extendVectorByOne_none, someInclusion_mulVec_none]
theorem rowSupportSize_prepend_some (j : ι') :
    rowSupportSize (prependExtendedColumn e v w) (e (some j)) = (if v j = 0 then 0 else 1) + rowSupportSize w j := by
  simp [rowSupportSize, Fin.sum_univ_succ, prependExtendedColumn_zero, prependExtendedColumn_succ, extendVectorByOne_some, someInclusion_mulVec_some]

theorem sum_option_equiv [Fintype ι] (f : ι → ℝ) : ∑ k, f k = f (e none) + ∑ j, f (e (some j)) := by
  rw [← e.sum_comp, Fintype.sum_option]

end OptionEquivalence

variable {A : ArithmeticModel} {ι κ : Type} [Fintype ι] [Fintype κ]

def index (ℓ : Nat.Primes) (S' S : A.M.Sub ι) (v : ι → ℤ) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.placeImage ℓ S') (A.placeImage ℓ S ⊔ SubmoduleModel.Sub.mapVector v (A.pl ℓ).T.o)

theorem placeImage_le_pow (ℓ : Nat.Primes) (S : A.M.Sub ι) : A.placeImage ℓ S ≤ (A.pl ℓ).T.o.pow ι := (A.pure2 ℓ S).1.2.1

theorem placeImage_comap (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) (T : A.M.Sub κ) :
    A.placeImage ℓ (T.comap2 (intMatrixCast ℚ s)) = (A.pl ℓ).T.o.pow ι ⊓ (A.placeImage ℓ T).comap2 s := by
  have := A.placeImage_inf_comap ℓ s ⊤ T
  rwa [top_inf_eq, lift_top2] at this

section Step
variable [DecidableEq ι] [DecidableEq κ] {s : Matrix κ ι ℤ} {r : Matrix ι κ ℤ} {c : ι → ℤ} {d : Matrix Unit ι ℤ}
  (h : Split2 s r c d)
include h

theorem Split2.index_comap_map_eq_localTerm (ℓ : Nat.Primes) (S : A.M.Sub ι) :
    index ℓ ((integerMatrixImage s S).comap2 (intMatrixCast ℚ s)) S c = A.localMapDefect ℓ s S := by
  rw [index, placeImage_comap, ← h.comap_map_eq2 _ (placeImage_le_pow ℓ S)]
  exact h.rel_pow_inf_comap _ _ (placeImage_le_pow ℓ _) _

theorem Split2.index_comap_mulVec (ℓ : Nat.Primes) (T' T : A.M.Sub κ) (u : κ → ℤ) :
    index ℓ (T'.comap2 (intMatrixCast ℚ s)) (T.comap2 (intMatrixCast ℚ s)) (r.mulVec u) = index ℓ T' T u := by
  rw [index, placeImage_comap, placeImage_comap, ← h.pow_inf_comap_sup_vector]
  exact h.rel_pow_inf_comap _ _ (placeImage_le_pow ℓ _) _

theorem Split2.comap_map_eq_sup_mapVector (S : A.M.Sub ι) :
    (integerMatrixImage s S).comap2 (intMatrixCast ℚ s) = S ⊔ SubmoduleModel.Sub.mapVector (fun k => (c k : ℚ)) ⊤ := by
  have := (h.splitting_map (Int.castRingHom ℚ)).comap_map_eq2 ⊤ (Z := S) (le_top.trans top_pow2.ge)
  rwa [top_pow2, top_inf_eq] at this

theorem Split2.comap_sup_mapVector (T : A.M.Sub κ) (u : κ → ℤ) :
    (T ⊔ SubmoduleModel.Sub.mapVector (fun j => (u j : ℚ)) ⊤).comap2 (intMatrixCast ℚ s) =
      T.comap2 (intMatrixCast ℚ s) ⊔ SubmoduleModel.Sub.mapVector (fun k => (r.mulVec u k : ℚ)) ⊤ := by
  have := (h.splitting_map (Int.castRingHom ℚ)).pow_inf_comap_sup_vector ⊤ T fun j => (u j : ℚ)
  rw [top_pow2, top_inf_eq, top_inf_eq] at this
  have hcast : (fun k => (r.mulVec u k : ℚ)) = (r.map (Int.castRingHom ℚ)).mulVec fun j => (u j : ℚ) := by
    funext k
    simp [Matrix.mulVec, dotProduct]
  rw [hcast]
  exact this

theorem Split2.dim_comap_eq_add_one (hc : Fintype.card ι = Fintype.card κ + 1) (T : A.M.Sub κ) :
    FiniteRankModel.relativeDimension (M := A.M) (T.comap2 (intMatrixCast ℚ s)) = FiniteRankModel.relativeDimension T + 1 := by
  rw [← A.mass]
  exact (h.splitting_map (Int.castRingHom ℚ)).dim_comap_of_card_succ A.M hc T

end Step

structure WeightedChain (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) {n : ℕ} (v : Matrix ι (Fin n) ℤ)
    (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ) : Prop where
  first : T 0 = S
  next : ∀ i : Fin n, T (i + 1) = T i ⊔ SubmoduleModel.Sub.mapVector (fun j => (v j i : ℚ)) ⊤
  last : T n = ⊤
  logEntryBound : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j
  ind : X = ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
    ∑ i : Fin n, index ℓ (T (i + 1)) (T i) fun j => v j i
  score : y = ∑ j, a j - ∑ i : Fin n, lam i * (FiniteRankModel.relativeDimension (T (i + 1)) - FiniteRankModel.relativeDimension (T i)) -
    ∑ j, Real.log (c j + rowSupportSize v j : ℕ)

omit [Fintype ι] in
theorem sub_eq_of_isEmpty [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' :=
  sub_ext fun x => by
    rw [Subsingleton.elim x 0]
    exact iff_of_true S.1.zero_mem S'.1.zero_mem

theorem WeightedChain.empty2 [IsEmpty ι] (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) :
    WeightedChain S a c 0 0 (n := 0) 0 (fun _ => S) 0 where
  first := rfl
  next i := i.elim0
  last := sub_eq_of_isEmpty _ _
  logEntryBound _ i := i.elim0
  ind := by simp
  score := by simp

theorem WeightedChain.prepend [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) {u : κ → ℤ} {s : Matrix κ ι ℤ}
    (hs : Split2 s (someInclusionMatrix e) (extendVectorByOne e u) (noneProjectionMatrix e)) {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ}
    {X : ℝ≥0∞} {y : ℝ} (hu : ∀ j, u j ≠ 0 → Real.log |(u j : ℝ)| ≤ a (e none) - a (e (some j)))
    {n : ℕ} {v : Matrix κ (Fin n) ℤ} {T : ℕ → A.M.Sub κ} {lam : Fin n → ℝ}
    (h : WeightedChain (integerMatrixImage s S) (fun j => a (e (some j))) (fun j => c (e (some j)) + if u j = 0 then 0 else 1)
      X y v T lam) :
    WeightedChain S a c (A.globalMapDefect s S + X) (y + a (e none) * (FiniteRankModel.relativeDimension S - FiniteRankModel.relativeDimension (integerMatrixImage s S)) - Real.log (1 + c (e none)))
      (prependExtendedColumn e u v) (fun i => i.rec S fun i _ => (T i).comap2 (intMatrixCast ℚ s)) (Fin.cons (a (e none)) lam) := by
  have hcard : Fintype.card ι = Fintype.card κ + 1 := by rw [← Fintype.card_congr e, Fintype.card_option]
  refine ⟨rfl, fun i => ?_, ?_, fun k i => ?_, ?_, ?_⟩
  · refine i.cases ?_ fun i => ?_
    · change (T 0).comap2 (intMatrixCast ℚ s) = _
      rw [h.first]
      exact hs.comap_map_eq_sup_mapVector S
    · change (T (i + 1)).comap2 (intMatrixCast ℚ s) = _
      rw [h.next i]
      exact hs.comap_sup_mapVector _ _
  · change (T n).comap2 (intMatrixCast ℚ s) = ⊤
    rw [h.last]
    exact comap_top2 _
  · obtain ⟨k, rfl⟩ := e.surjective k
    refine i.cases ?_ fun i => ?_ <;> cases k with
    | none => simp [prependExtendedColumn_zero, prependExtendedColumn_succ, extendVectorByOne_none, someInclusion_mulVec_none]
    | some j =>
      simp only [prependExtendedColumn_zero, prependExtendedColumn_succ, extendVectorByOne_some, someInclusion_mulVec_some, Fin.cons_zero, Fin.cons_succ]
      first | exact hu j | exact h.logEntryBound j i
  · rw [h.ind, globalMapDefect, ← ENNReal.tsum_add]
    refine tsum_congr fun ℓ => ?_
    rw [← mul_add, Fin.sum_univ_succ, ← hs.index_comap_map_eq_localTerm ℓ S, ← h.first]
    congr 2
    exact Finset.sum_congr rfl fun i _ => (hs.index_comap_mulVec ℓ _ _ _).symm
  · rw [h.score, sum_option_equiv e, sum_option_equiv e, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, hs.dim_comap_eq_add_one hcard, h.first,
      rowSupportSize_prepend_none, rowSupportSize_prepend_some, add_assoc, add_sub_add_right_eq_sub, Nat.rec_zero]
    rw [Nat.cast_add (c (e none)), Nat.cast_one, add_comm (c (e none) : ℝ)]
    ring

theorem WeightedChain.ne_top_and_to_real_add_le {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.basicSubs) {a : ι → ℝ} {c : ι → ℕ} {X : ℝ≥0∞}
    {y : ℝ} {n : ℕ} {v : Matrix ι (Fin n) ℤ} {T : ℕ → A.M.Sub ι} {lam : Fin n → ℝ}
    (h : WeightedChain (LocalModels.productSub U) a c X y v T lam) :
    X ≠ ∞ ∧ X.toReal + y ≤ ∑ j, (a j * FiniteRankModel.relativeDimension (U j) + Real.binEntropy (FiniteRankModel.relativeDimension (U j))) := by
  classical
  obtain ⟨w, hw, hle⟩ := A.matrixCondition n U v T hU h.first h.next h.last
  have hX : X ≤ ENNReal.ofReal (transportEntropy (Matrix.fromCols (1 : Matrix ι ι ℤ) v) w) := h.ind.le.trans hle
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX, ?_⟩
  have h1 := ENNReal.toReal_le_of_le_ofReal (transportEntropy_nonneg hw) hX
  have h2 := transportEntropy_fromCols_one_le hw h.logEntryBound c
  rw [h.score]
  linarith

end SplitMatrixActions
end AuxiliaryTheory
