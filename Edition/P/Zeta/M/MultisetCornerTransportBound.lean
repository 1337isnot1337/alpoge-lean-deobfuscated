/- Reading edition
Bounds a function on bounded multisets of grid points by moving points along columns with
controlled cost, proving that n copies of the corner (r1,r2) cost at most
4n(r1+1)(r2+1)²δ.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.CornerMultisetBound

def AdmissibleScale (r₁ r₂ N : ℕ) (M : Multiset (ℕ × ℕ)) : Prop := (∀ t ∈ M, t.1 ≤ r₁ ∧ t.2 ≤ r₂) ∧ Multiset.card M ≤ N

theorem admissibleScale_of_bounds {r₁ r₂ N : ℕ} {S : Multiset (ℕ × ℕ)} (h1 : ∀ t ∈ S, t.1 ≤ r₁ ∧ t.2 ≤ r₂)
    (h2 : Multiset.card S ≤ N) : AdmissibleScale r₁ r₂ N S :=
  And.intro h1 h2

def mapVector (c k : ℕ) : Multiset (ℕ × ℕ) := (Multiset.range k).map fun j => (c, j + 1)

theorem map_vector_zero (c : ℕ) : mapVector c 0 = 0 := by simp [mapVector]

theorem mapVector_succ (c k : ℕ) : mapVector c (k + 1) = (c, k + 1) ::ₘ mapVector c k := by
  simp [mapVector, Multiset.range_succ]

theorem card_mapVector (c k : ℕ) : Multiset.card (mapVector c k) = k := by simp [mapVector]

theorem bounded_cons {r₁ r₂ a b : ℕ} {S : Multiset (ℕ × ℕ)} (ha : a ≤ r₁) (hb : b ≤ r₂)
    (hS : ∀ u ∈ S, u.1 ≤ r₁ ∧ u.2 ≤ r₂) : ∀ u ∈ (a, b) ::ₘ S, u.1 ≤ r₁ ∧ u.2 ≤ r₂ := by
  intro u hu
  rcases Multiset.mem_cons.1 hu with rfl | hu
  · exact ⟨ha, hb⟩
  · exact hS u hu

theorem coordinate_bounds_add {r₁ r₂ : ℕ} {S T : Multiset (ℕ × ℕ)} (hS : ∀ u ∈ S, u.1 ≤ r₁ ∧ u.2 ≤ r₂)
    (hT : ∀ u ∈ T, u.1 ≤ r₁ ∧ u.2 ≤ r₂) : ∀ u ∈ S + T, u.1 ≤ r₁ ∧ u.2 ≤ r₂ := by
  intro u hu
  rcases Multiset.mem_add.1 hu with hu | hu
  · exact hS u hu
  · exact hT u hu

theorem mapVector_bounded {r₁ r₂ c k : ℕ} (hc : c ≤ r₁) (hk : k ≤ r₂) :
    ∀ u ∈ mapVector c k, u.1 ≤ r₁ ∧ u.2 ≤ r₂ := by
  intro u hu
  simp only [mapVector, Multiset.mem_map, Multiset.mem_range] at hu
  obtain ⟨j, hj, rfl⟩ := hu
  exact ⟨hc, show j + 1 ≤ r₂ by omega⟩

theorem uniform_bound_of_band_approximant {r₁ r₂ N : ℕ} {δ : ℝ} {φ : Multiset (ℕ × ℕ) → ℝ}
    (hAddRelation : ∀ M t, AdmissibleScale r₁ r₂ N (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (X : Multiset (ℕ × ℕ)) (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (c : ℕ) (hc : c ≤ r₁) (k : ℕ)
    (hk : k ≤ r₂) (hN : Multiset.card X + k ≤ N) : φ X ≤ φ (X + mapVector c k) + k * δ := by
  induction k with
  | zero => simp [map_vector_zero]
  | succ k ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := hAddRelation (X + mapVector c k) (c, k + 1)
      (admissibleScale_of_bounds (bounded_cons hc hk (coordinate_bounds_add hX (mapVector_bounded hc (by omega))))
        (by simp only [Multiset.card_cons, Multiset.card_add, card_mapVector]; omega))
    rw [mapVector_succ, Multiset.add_cons]
    push_cast
    linarith

theorem shift {r₁ r₂ N : ℕ} {δ : ℝ} {φ : Multiset (ℕ × ℕ) → ℝ}
    (hAddRelation : ∀ M t, AdmissibleScale r₁ r₂ N (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (hStep46 : ∀ M t, AdmissibleScale r₁ r₂ N (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, AdmissibleScale r₁ r₂ N ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ)
    (c : ℕ) (hc : c + 1 ≤ r₁) (k : ℕ) (hk : k + 1 ≤ r₂) (X : Multiset (ℕ × ℕ))
    (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (hN : Multiset.card X + k + 3 ≤ N) :
    φ ((c + 1, k + 1) ::ₘ (X + mapVector c k)) ≤ φ (X + mapVector c (k + 1)) + (k + 3) * δ := by
  induction k generalizing X with
  | zero =>
    have h1 := hAddRelation ((c + 1, 1) ::ₘ X) (c, 0)
      (admissibleScale_of_bounds (bounded_cons (by omega) (by omega) (bounded_cons hc (by omega) hX))
        (by simp only [Multiset.card_cons]; omega))
    have h2 := hswap X c 0
      (admissibleScale_of_bounds (bounded_cons hc hk (bounded_cons (by omega) (by omega) hX))
        (by simp only [Multiset.card_cons]; omega))
    have h3 := hStep46 ((c, 1) ::ₘ X) (c + 1, 0)
      (admissibleScale_of_bounds (bounded_cons hc (by omega) (bounded_cons (by omega) (by omega) hX))
        (by simp only [Multiset.card_cons]; omega)) (Or.inr rfl)
    rw [Multiset.cons_swap] at h1
    rw [mapVector_succ]
    simp only [map_vector_zero, add_zero, Multiset.add_cons, Nat.cast_zero, zero_add] at h1 h2 h3 ⊢
    linarith
  | succ k ih =>
    have hSwapSucc := hswap (X + mapVector c k) c (k + 1)
      (admissibleScale_of_bounds (bounded_cons hc hk (bounded_cons (by omega) (by omega)
        (coordinate_bounds_add hX (mapVector_bounded (by omega) (by omega)))))
        (by simp only [Multiset.card_cons, Multiset.card_add, card_mapVector]; omega))
    have hi := ih (by omega) ((c, k + 1 + 1) ::ₘ X) (bounded_cons (by omega) hk hX)
      (by simp only [Multiset.card_cons]; omega)
    have e1 : X + mapVector c (k + 1) = (c, k + 1) ::ₘ (X + mapVector c k) := by
      rw [mapVector_succ, Multiset.add_cons]
    have e2 : ((c, k + 1 + 1) ::ₘ X) + mapVector c k = (c, k + 1 + 1) ::ₘ (X + mapVector c k) :=
      Multiset.cons_add _ _ _
    have hConsAddMapVectorEq : ((c, k + 1 + 1) ::ₘ X) + mapVector c (k + 1) = X + mapVector c (k + 1 + 1) := by
      rw [Multiset.cons_add, mapVector_succ c (k + 1), Multiset.add_cons]
    rw [e2, hConsAddMapVectorEq] at hi
    rw [e1]
    push_cast at hi ⊢
    linarith

theorem model_integral_pos {r₁ r₂ N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {φ : Multiset (ℕ × ℕ) → ℝ}
    (hAddRelation : ∀ M t, AdmissibleScale r₁ r₂ N (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (hStep46 : ∀ M t, AdmissibleScale r₁ r₂ N (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, AdmissibleScale r₁ r₂ N ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ)
    (c : ℕ) (hc : c + 1 ≤ r₁) (b : ℕ) (hb : b ≤ r₂) (X : Multiset (ℕ × ℕ))
    (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (hN : Multiset.card X + b + 2 ≤ N) :
    φ (X + mapVector (c + 1) b) ≤ φ (X + mapVector c b) + b * (b + 2) * δ := by
  induction b generalizing X with
  | zero => simp [map_vector_zero]
  | succ b ih =>
    have hi := ih (by omega) ((c + 1, b + 1) ::ₘ X) (bounded_cons hc hb hX)
      (by simp only [Multiset.card_cons]; omega)
    have hs := shift hAddRelation hStep46 hswap c hc b hb X hX (by omega)
    have e : ((c + 1, b + 1) ::ₘ X) + mapVector c b = (c + 1, b + 1) ::ₘ (X + mapVector c b) :=
      Multiset.cons_add _ _ _
    rw [e] at hi
    rw [mapVector_succ (c + 1) b, Multiset.add_cons, ← Multiset.cons_add]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hδ]

theorem extension_of_compatible_data {r₁ r₂ N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {φ : Multiset (ℕ × ℕ) → ℝ}
    (hAddRelation : ∀ M t, AdmissibleScale r₁ r₂ N (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (hStep46 : ∀ M t, AdmissibleScale r₁ r₂ N (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, AdmissibleScale r₁ r₂ N ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ)
    (b : ℕ) (hb : b ≤ r₂) (X : Multiset (ℕ × ℕ)) (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂)
    (hN : Multiset.card X + b + 2 ≤ N) (c : ℕ) (hc : c ≤ r₁) :
    φ (X + mapVector c b) ≤ φ (X + mapVector 0 b) + c * (b * (b + 2)) * δ := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 := model_integral_pos hδ hAddRelation hStep46 hswap c hc b hb X hX hN
    have h2 := ih (by omega)
    push_cast
    nlinarith

theorem clear {r₁ r₂ N : ℕ} {δ : ℝ} {φ : Multiset (ℕ × ℕ) → ℝ}
    (hStep46 : ∀ M t, AdmissibleScale r₁ r₂ N (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (X : Multiset (ℕ × ℕ)) (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (b : ℕ) (hb : b ≤ r₂)
    (hN : Multiset.card X + b ≤ N) : φ (X + mapVector 0 b) ≤ φ X + b * δ := by
  induction b with
  | zero => simp [map_vector_zero]
  | succ b ih =>
    have h1 := hStep46 (X + mapVector 0 b) (0, b + 1)
      (admissibleScale_of_bounds (bounded_cons (Nat.zero_le _) hb (coordinate_bounds_add hX (mapVector_bounded (Nat.zero_le _)
        (by omega)))) (by simp only [Multiset.card_cons, Multiset.card_add, card_mapVector]; omega))
      (Or.inl rfl)
    have h2 := ih (by omega) (by omega)
    rw [mapVector_succ, Multiset.add_cons]
    push_cast
    linarith

theorem add_corner_cost_le {r₁ r₂ n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {φ : Multiset (ℕ × ℕ) → ℝ}
    (hAddRelation : ∀ M t, AdmissibleScale r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (hStep46 : ∀ M t, AdmissibleScale r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) →
      φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, AdmissibleScale r₁ r₂ (n + r₂ + 1) ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ)
    (X : Multiset (ℕ × ℕ)) (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (hN : Multiset.card X + 1 ≤ n) :
    φ ((r₁, r₂) ::ₘ X) ≤ φ X + 4 * (r₁ + 1) * (r₂ + 1) ^ 2 * δ := by
  have hr1 : (0 : ℝ) ≤ r₁ := Nat.cast_nonneg _
  have hRTwoCastNonneg : (0 : ℝ) ≤ r₂ := Nat.cast_nonneg _
  by_cases h0 : r₁ = 0 ∨ r₂ = 0
  · have h := hStep46 X (r₁, r₂) (admissibleScale_of_bounds (bounded_cons le_rfl le_rfl hX)
      (by simp only [Multiset.card_cons]; omega)) h0
    have hC : (1 : ℝ) ≤ 4 * (r₁ + 1) * (r₂ + 1) ^ 2 := by
      nlinarith [mul_nonneg hr1 hRTwoCastNonneg, mul_nonneg hRTwoCastNonneg hRTwoCastNonneg, mul_nonneg hr1 (mul_nonneg hRTwoCastNonneg hRTwoCastNonneg)]
    nlinarith [mul_nonneg (sub_nonneg.2 hC) hδ]
  · push_neg at h0
    obtain ⟨c, rfl⟩ : ∃ c, r₁ = c + 1 := ⟨r₁ - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, r₂ = k + 1 := ⟨r₂ - 1, by omega⟩
    have hf := uniform_bound_of_band_approximant hAddRelation ((c + 1, k + 1) ::ₘ X) (bounded_cons le_rfl le_rfl hX) c (by omega) k
      (by omega) (by simp only [Multiset.card_cons]; omega)
    rw [Multiset.cons_add] at hf
    have hs := shift hAddRelation hStep46 hswap c le_rfl k le_rfl X hX (by omega)
    have hd := extension_of_compatible_data hδ hAddRelation hStep46 hswap (k + 1) le_rfl X hX (by omega) c (by omega)
    have hc := clear hStep46 X hX (k + 1) le_rfl (by omega)
    push_cast at hd hc ⊢
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have hKCastNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hDifferenceNonneg : (0 : ℝ) ≤ 4 * ((c : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 1) ^ 2 -
        ((k : ℝ) + ((k : ℝ) + 3) + (c : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 1 + 2)) + ((k : ℝ) + 1)) := by
      nlinarith [mul_nonneg hc0 (sq_nonneg ((k : ℝ) + 2)), sq_nonneg (k : ℝ)]
    nlinarith [mul_nonneg hDifferenceNonneg hδ]

theorem replicate_corner_le (r₁ r₂ n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (φ : Multiset (ℕ × ℕ) → ℝ) (h0 : φ 0 = 0)
    (hAddRelation : ∀ M t, AdmissibleScale r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (hStep46 : ∀ M t, AdmissibleScale r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, AdmissibleScale r₁ r₂ (n + r₂ + 1) ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ) :
    φ (n • {(r₁, r₂)}) ≤ 4 * n * (r₁ + 1) * (r₂ + 1) ^ 2 * δ := by
  have key : ∀ m, m ≤ n →
      φ (Multiset.replicate m (r₁, r₂)) ≤ m * (4 * (r₁ + 1) * (r₂ + 1) ^ 2 * δ) := by
    intro m
    induction m with
    | zero => intro _; simp [h0]
    | succ m ih =>
      intro hm
      have h1 := add_corner_cost_le hδ hAddRelation hStep46 hswap (Multiset.replicate m (r₁, r₂))
        (fun u hu => by rw [Multiset.eq_of_mem_replicate hu]; exact ⟨le_rfl, le_rfl⟩)
        (by rw [Multiset.card_replicate]; omega)
      have h2 := ih (by omega)
      rw [Multiset.replicate_succ]
      push_cast
      linarith
  rw [Multiset.nsmul_singleton]
  exact (key n le_rfl).trans_eq (by ring)

end ZetaTheory.CornerMultisetBound

end
