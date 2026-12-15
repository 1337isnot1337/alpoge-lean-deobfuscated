/- Reading edition
Analyzes shift pullbacks and cell closures of coordinate subobjects through coordinate
splittings, proving degree is subadditive up to logarithmic losses and bounded by prefix
cell degrees plus the shifted tail.
-/

module
public import P.AuxiliaryBounds.V.VertexSymmetricPowerSubobjects

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates
namespace ExpansionMatrix
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ}

namespace CellDegreeDecomposition

def prependZeros2 (h : LocalExpansionData L) (q : ℕ) {r : ℕ} (x : Fin (r - q) → h.W.M.W) : Fin r → h.W.M.W :=
  fun j => if hj : q ≤ (j : ℕ) then x ⟨j - q, by have := j.isLt; omega⟩ else 0

open Polynomial in
theorem action_shiftMatrix_eq_padZeros (q r : ℕ) (x : Fin (r - q) → h.W.M.W) :
    AuxiliaryTheory.act2 h.W.M.W (toF (𝔽 := L) (LocalModels.multMatrix (X ^ q : (𝓞 L)[X]) (r - q) r)) x = prependZeros2 h q x := by
  funext j
  rw [AuxiliaryTheory.arithmeticAction_apply]
  simp only [toF, Matrix.map_apply, LocalModels.multMatrix, ← pow_add, Polynomial.coeff_X_pow]
  unfold prependZeros2
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨(j : ℕ) - q, by have := j.isLt; omega⟩]
    · have e : (j : ℕ) = q + ((j : ℕ) - q) := by omega
      simp only [Fin.val_mk]
      rw [if_pos e]
      simp
    · intro b _ hb
      have : (j : ℕ) ≠ q + (b : ℕ) := by
        intro e
        apply hb
        ext
        simp only
        omega
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    have : (j : ℕ) ≠ q + (i : ℕ) := by omega
    simp [this]

theorem arithmetic_action_to_f_of_pos {e : ℕ} (he : 0 < e) (x : Fin e → h.W.M.W) :
    AuxiliaryTheory.act2 h.W.M.W (toF (𝔽 := L) (LocalModels.coord2 (𝓞 L) e 0)) x = fun _ => x ⟨0, he⟩ := by
  funext u
  rw [AuxiliaryTheory.arithmeticAction_apply]
  simp only [toF, Matrix.map_apply, LocalModels.coord2]
  rw [Finset.sum_eq_single ⟨0, he⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun e => hb (Fin.ext e)
    simp [this]
  · simp

theorem mem_shiftComap_iff {q r : ℕ} {G : h.W.M.Sub (Fin r)} {x : Fin (r - q) → h.W.M.W} :
    x ∈ (shiftComap h q G).1 ↔ prependZeros2 h q x ∈ G.1 := by
  unfold shiftComap
  rw [SubmoduleModel.Sub.mem_comap2, action_shiftMatrix_eq_padZeros]

theorem mem_cellClosure_iff {i r : ℕ} (hi : i < r) {G : h.W.M.Sub (Fin r)} {c : Unit → h.W.M.W} :
    c ∈ (cellClosure h i G).1 ↔ ∃ g ∈ G.1, (∀ j : Fin r, (j : ℕ) < i → g j = 0) ∧ g ⟨i, hi⟩ = c () := by
  unfold cellClosure
  rw [SubmoduleModel.Sub.mem_map2]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_shiftComap_iff] at hx
    refine ⟨prependZeros2 h i x, hx, fun j hj => ?_, ?_⟩
    · simp [prependZeros2, not_le.mpr hj]
    · rw [arithmetic_action_to_f_of_pos (by omega)]
      simp [prependZeros2]
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun j => g ⟨i + j, by have := j.isLt; omega⟩, ?_, ?_⟩
    · rw [mem_shiftComap_iff]
      convert hg using 1
      funext j
      unfold prependZeros2
      split_ifs with hj
      · exact congrArg g (Fin.ext (show i + ((j : ℕ) - i) = (j : ℕ) by omega))
      · exact (h0 j (by omega)).symm
    · rw [arithmetic_action_to_f_of_pos (by omega)]
      funext u
      simpa using hc

theorem arithmeticAction_permMatrix {κ κ' : Type} [Fintype κ] [DecidableEq κ'] (σ : κ ≃ κ') (x : κ → h.W.M.W) :
    AuxiliaryTheory.act2 h.W.M.W (equivMatrix L σ) x = x ∘ σ.symm := by
  funext k'
  rw [AuxiliaryTheory.arithmeticAction_apply, Finset.sum_eq_single (σ.symm k')]
  · simp [equivMatrix]
  · intro b _ hb
    have : σ b ≠ k' := fun e => hb (by rw [← e]; simp)
    simp [equivMatrix, this]
  · simp

theorem mem_reindex {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ'] (σ : κ ≃ κ') {S : h.W.M.Sub κ}
    {y : κ' → h.W.M.W} : y ∈ (S.map (equivMatrix L σ)).1 ↔ y ∘ σ ∈ S.1 := by
  rw [SubmoduleModel.Sub.mem_map2]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [arithmeticAction_permMatrix]
    convert hx using 1
    funext i
    simp
  · intro hy
    refine ⟨y ∘ σ, hy, ?_⟩
    rw [arithmeticAction_permMatrix]
    funext k'
    simp

theorem arithmeticAction_sndInclusion {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (x : κ' → h.W.M.W) :
    AuxiliaryTheory.act2 h.W.M.W ((inclRight κ κ').map (Int.castRingHom L)) x = Sum.elim (0 : κ → h.W.M.W) x := by
  funext j
  rw [AuxiliaryTheory.arithmeticAction_apply]
  rcases j with i | k'
  · simp [inclRight]
  · simp [inclRight]

theorem arithmeticAction_fstProjection {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (x : κ ⊕ κ' → h.W.M.W) :
    AuxiliaryTheory.act2 h.W.M.W ((projLeft κ κ').map (Int.castRingHom L)) x = x ∘ Sum.inl := by
  funext i
  rw [AuxiliaryTheory.arithmeticAction_apply, Fintype.sum_sum_type]
  simp [projLeft]

theorem mem_flat {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {S : h.W.M.Sub (κ ⊕ κ')}
    {x : κ' → h.W.M.W} : x ∈ (S.comap2 ((inclRight κ κ').map (Int.castRingHom L))).1 ↔ Sum.elim (0 : κ → h.W.M.W) x ∈ S.1 := by
  rw [SubmoduleModel.Sub.mem_comap2, arithmeticAction_sndInclusion]

theorem mem_fstProjection {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {S : h.W.M.Sub (κ ⊕ κ')}
    {y : κ → h.W.M.W} : y ∈ (S.map ((projLeft κ κ').map (Int.castRingHom L))).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [SubmoduleModel.Sub.mem_map2]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ Sum.inr, ?_⟩
    rw [arithmeticAction_fstProjection, Sum.elim_comp_inl_inr]
    exact hx
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by rw [arithmeticAction_fstProjection]; rfl⟩

def finSumSubEquiv (a r : ℕ) (ha : a ≤ r) : Fin a ⊕ Fin (r - a) ≃ Fin r :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem splitCoordinate_inl {a r : ℕ} (ha : a ≤ r) (i : Fin a) :
    finSumSubEquiv a r ha (.inl i) = ⟨i, by have := i.isLt; omega⟩ := by
  ext
  simp [finSumSubEquiv]

theorem splitCoordinate_inr {a r : ℕ} (ha : a ≤ r) (k : Fin (r - a)) :
    finSumSubEquiv a r ha (.inr k) = ⟨a + k, by have := k.isLt; omega⟩ := by
  ext
  simp [finSumSubEquiv]

theorem splitCoordinate_symm_of_lt {a r : ℕ} (ha : a ≤ r) (j : Fin r) (hj : (j : ℕ) < a) :
    (finSumSubEquiv a r ha).symm j = .inl ⟨j, hj⟩ := by
  rw [Equiv.symm_apply_eq, splitCoordinate_inl]

theorem comap_inclRight_split_eq_shiftComap {a r : ℕ} (ha : a ≤ r) (G : h.W.M.Sub (Fin r)) :
    (G.map (equivMatrix L (finSumSubEquiv a r ha).symm)).comap2 ((inclRight (Fin a) (Fin (r - a))).map (Int.castRingHom L)) =
      shiftComap h a G := by
  refine SubmoduleModel.Sub.ext fun x => ?_
  rw [mem_flat, mem_reindex, mem_shiftComap_iff]
  suffices e : (Sum.elim (0 : Fin a → h.W.M.W) x ∘ (finSumSubEquiv a r ha).symm) = prependZeros2 h a x by rw [e]
  funext j
  obtain ⟨p, rfl⟩ := (finSumSubEquiv a r ha).surjective j
  rcases p with i | k
  · have := i.isLt
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Pi.zero_apply]
    simp only [splitCoordinate_inl, prependZeros2]
    rw [dif_neg (show ¬ a ≤ (i : ℕ) from not_le.mpr this)]
  · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    simp only [splitCoordinate_inr, prependZeros2]
    rw [dif_pos (by simp)]
    exact (congrArg x (Fin.ext (show a + (k : ℕ) - a = (k : ℕ) by omega))).symm

theorem cellClosure_projLeft_split {a r i : ℕ} (ha : a ≤ r) (hi : i < a) (G : h.W.M.Sub (Fin r)) :
    cellClosure h i ((G.map (equivMatrix L (finSumSubEquiv a r ha).symm)).map ((projLeft (Fin a) (Fin (r - a))).map
      (Int.castRingHom L))) = cellClosure h i G := by
  refine SubmoduleModel.Sub.ext fun c => ?_
  rw [mem_cellClosure_iff hi, mem_cellClosure_iff (by omega)]
  constructor
  · rintro ⟨g, hg, h0, hc⟩
    rw [mem_fstProjection] at hg
    obtain ⟨z, hz⟩ := hg
    rw [mem_reindex] at hz
    refine ⟨_, hz, fun j hj => ?_, ?_⟩
    · simp only [Function.comp_apply, splitCoordinate_symm_of_lt ha j (by omega), Sum.elim_inl]
      exact h0 _ hj
    · simp only [Function.comp_apply, splitCoordinate_symm_of_lt ha ⟨i, (by omega : i < r)⟩ hi, Sum.elim_inl]
      exact hc
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨g ∘ finSumSubEquiv a r ha ∘ Sum.inl, ?_, fun j hj => ?_, ?_⟩
    · rw [mem_fstProjection]
      refine ⟨g ∘ finSumSubEquiv a r ha ∘ Sum.inr, ?_⟩
      rw [mem_reindex]
      convert hg using 1
      funext j
      obtain ⟨p, rfl⟩ := (finSumSubEquiv a r ha).surjective j
      rcases p with i | k <;> simp
    · simp only [Function.comp_apply, splitCoordinate_inl]
      exact h0 _ hj
    · simp only [Function.comp_apply, splitCoordinate_inl]
      exact hc

theorem cellClosure_shiftComap {a r j : ℕ} (ha : a ≤ r) (hj : j < r - a) (G : h.W.M.Sub (Fin r)) :
    cellClosure h j (shiftComap h a G) = cellClosure h (a + j) G := by
  refine SubmoduleModel.Sub.ext fun c => ?_
  rw [mem_cellClosure_iff hj, mem_cellClosure_iff (by omega)]
  constructor
  · rintro ⟨f, hf, h0, hc⟩
    rw [mem_shiftComap_iff] at hf
    refine ⟨_, hf, fun t ht => ?_, ?_⟩
    · unfold prependZeros2
      split_ifs with h'
      · exact h0 _ (by simp only; omega)
      · rfl
    · unfold prependZeros2
      rw [dif_pos (by simp)]
      refine (congrArg f (Fin.ext ?_)).trans hc
      show a + j - a = j
      omega
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun t => g ⟨a + t, by have := t.isLt; omega⟩, ?_, fun t ht => h0 _ (by simp only; omega), ?_⟩
    · rw [mem_shiftComap_iff]
      convert hg using 1
      funext t
      unfold prependZeros2
      split_ifs with h'
      · exact congrArg g (Fin.ext (show a + ((t : ℕ) - a) = (t : ℕ) by omega))
      · exact (h0 t (by omega)).symm
    · exact hc

theorem cellClosure_zero_fin_one (G : h.W.M.Sub (Fin 1)) : cellClosure h 0 G = G.map (equivMatrix L finOneEquiv) := by
  refine SubmoduleModel.Sub.ext fun c => ?_
  rw [mem_cellClosure_iff (by norm_num), mem_reindex]
  constructor
  · rintro ⟨g, hg, -, hc⟩
    convert hg using 1
    funext j
    rw [Fin.fin_one_eq_zero j]
    exact hc.symm
  · intro hc
    exact ⟨_, hc, fun j hj => absurd hj (Nat.not_lt_zero _), rfl⟩

theorem degree_le_comap_add_map {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub (κ ⊕ κ')) (hS : h.W.Generated S) :
    h.normalizedDegreeScore S - Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.normalizedDegreeScore (S.comap2 ((inclRight κ κ').map (Int.castRingHom L))) +
        h.normalizedDegreeScore (S.map ((projLeft κ κ').map (Int.castRingHom L))) := by
  have hc := h.score_projection_inclusion_bound S hS
  have key : ∀ X : ℝ, 0 ≤ X → h.normalizedDegreeScore S - Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.normalizedDegreeScore S + X - Fintype.card (κ ⊕ κ') * Real.log 2 := fun X hX => by linarith
  refine le_trans (key _ (div_nonneg ?_ (Nat.cast_nonneg _))) hc
  exact tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem degree_le_sum_cellClosure {r : ℕ} {G : h.W.M.Sub (Fin r)} (hG : h.W.Generated G) :
    h.normalizedDegreeScore G - r * Nat.clog 2 r * Real.log 2 ≤ ∑ i ∈ Finset.range r, h.normalizedDegreeScore (cellClosure h i G) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 2 with hr | hr
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · simpa using h.frobeniusFamilyScore_nonpos G hG
    · simp only [Nat.cast_one, Nat.clog_one_right, Nat.cast_zero, mul_zero, zero_mul, sub_zero,
        Finset.sum_range_one]
      rw [cellClosure_zero_fin_one, h.score_map_equiv _ _            hG]
  · set a := (r + 1) / 2 with ha
    have haLeR : a ≤ r := by omega
    have haLtR : a < r := by omega
    have hb : r - a ≤ a := by omega
    have hb1 : r - a < r := by omega
    have hG' : h.W.Generated (G.map (equivMatrix L (finSumSubEquiv a r haLeR).symm)) := SubmoduleModel.Generated.map _ hG
    have hIndexWeightEq : h.normalizedDegreeScore (G.map (equivMatrix L (finSumSubEquiv a r haLeR).symm)) = h.normalizedDegreeScore G := h.score_map_equiv _ _ hG
    have hCut3 := degree_le_comap_add_map _ hG'
    have hcard : (Fintype.card (Fin a ⊕ Fin (r - a)) : ℝ) = r := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' haLeR]
    rw [comap_inclRight_split_eq_shiftComap, hIndexWeightEq, hcard] at hCut3
    have h1 := ih a haLtR (G := (G.map (equivMatrix L (finSumSubEquiv a r haLeR).symm)).map
      ((projLeft (Fin a) (Fin (r - a))).map (Int.castRingHom L))) (SubmoduleModel.Generated.map _ hG')
    have h2 := ih (r - a) hb1 (G := shiftComap h a G) (SubmoduleModel.Generated.comap _ hG)
    have hs1 : ∑ i ∈ Finset.range a, h.normalizedDegreeScore (cellClosure h i ((G.map (equivMatrix L (finSumSubEquiv a r haLeR).symm)).map
        ((projLeft (Fin a) (Fin (r - a))).map (Int.castRingHom L)))) =
        ∑ i ∈ Finset.range a, h.normalizedDegreeScore (cellClosure h i G) :=
      Finset.sum_congr rfl fun i hi => by rw [cellClosure_projLeft_split haLeR (Finset.mem_range.1 hi)]
    have hSumEq : ∑ j ∈ Finset.range (r - a), h.normalizedDegreeScore (cellClosure h j (shiftComap h a G)) =
        ∑ j ∈ Finset.range (r - a), h.normalizedDegreeScore (cellClosure h (a + j) G) :=
      Finset.sum_congr rfl fun j hj => by rw [cellClosure_shiftComap haLeR (Finset.mem_range.1 hj)]
    have hsplit := Finset.sum_range_add (fun i => h.normalizedDegreeScore (cellClosure h i G)) a (r - a)
    rw [Nat.add_sub_cancel' haLeR] at hsplit
    rw [hs1] at h1
    rw [hSumEq] at h2
    rw [hsplit]
    have hClogEq : Nat.clog 2 r = Nat.clog 2 a + 1 := by
      rw [Nat.clog_of_one_lt (by norm_num) (by omega)]
      congr 2
    have hClogSubLe : Nat.clog 2 (r - a) ≤ Nat.clog 2 a := Nat.clog_mono_right _ hb
    have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hRCastSplit : (r : ℝ) = a + ((r - a : ℕ) : ℝ) := by rw [Nat.cast_sub haLeR]; ring
    have hmono : ((r - a : ℕ) : ℝ) * (Nat.clog 2 (r - a) : ℝ) * Real.log 2 ≤
        ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      have : (Nat.clog 2 (r - a) : ℝ) ≤ Nat.clog 2 a := by exact_mod_cast hClogSubLe
      have h0 : (0 : ℝ) ≤ ((r - a : ℕ) : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) hL.le
    have hLogExpand2 : (r : ℝ) * (Nat.clog 2 r : ℝ) * Real.log 2 =
        r * Real.log 2 + a * (Nat.clog 2 a : ℝ) * Real.log 2 +
          ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      rw [hClogEq]
      push_cast
      rw [hRCastSplit]
      ring
    linarith

end CellDegreeDecomposition

open CellDegreeDecomposition in
theorem exists_degree_le_prefix_cells_add_tail : ∃ c : ℝ, 0 ≤ c ∧ ∀ {r q : ℕ}, q ≤ r → ∀ {G : h.W.M.Sub (Fin r)}, h.W.Generated G →
    h.normalizedDegreeScore G - c * ((r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2) ≤
      ∑ i ∈ Finset.range q, h.normalizedDegreeScore (cellClosure h i G) + h.normalizedDegreeScore (shiftComap h q G) := by
  refine ⟨1, zero_le_one, ?_⟩
  intro r q hq G hG
  rw [one_mul]
  have hG' : h.W.Generated (G.map (equivMatrix L (finSumSubEquiv q r hq).symm)) := SubmoduleModel.Generated.map _ hG
  have hIndexWeightEq : h.normalizedDegreeScore (G.map (equivMatrix L (finSumSubEquiv q r hq).symm)) = h.normalizedDegreeScore G := h.score_map_equiv _ _ hG
  have hCut3 := degree_le_comap_add_map _ hG'
  have hcard : (Fintype.card (Fin q ⊕ Fin (r - q)) : ℝ) = r := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' hq]
  rw [comap_inclRight_split_eq_shiftComap, hIndexWeightEq, hcard] at hCut3
  have h1 := degree_le_sum_cellClosure (SubmoduleModel.Generated.map ((projLeft (Fin q) (Fin (r - q))).map (Int.castRingHom L)) hG')
  have hs1 : ∑ i ∈ Finset.range q, h.normalizedDegreeScore (cellClosure h i ((G.map (equivMatrix L (finSumSubEquiv q r hq).symm)).map
      ((projLeft (Fin q) (Fin (r - q))).map (Int.castRingHom L)))) =
      ∑ i ∈ Finset.range q, h.normalizedDegreeScore (cellClosure h i G) :=
    Finset.sum_congr rfl fun i hi => by rw [cellClosure_projLeft_split hq (Finset.mem_range.1 hi)]
  rw [hs1] at h1
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hClogEq : (Nat.clog 2 q : ℝ) ≤ Nat.clog 2 r := by exact_mod_cast Nat.clog_mono_right _ hq
  have hqr : (q : ℝ) ≤ r := by exact_mod_cast hq
  have hmono : (q : ℝ) * (Nat.clog 2 q : ℝ) * Real.log 2 ≤ r * (Nat.clog 2 r : ℝ) * Real.log 2 := by
    have hClogNonneg : (0 : ℝ) ≤ Nat.clog 2 q := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul hqr hClogEq hClogNonneg (Nat.cast_nonneg _)) hL.le
  have hLogExpand2 : (r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2 =
      r * Real.log 2 + r * (Nat.clog 2 r : ℝ) * Real.log 2 := by ring
  linarith

end ExpansionMatrix
end ZeroEstimates.Field
