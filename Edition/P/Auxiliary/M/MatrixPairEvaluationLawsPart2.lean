/- Reading edition
Collects laws for exponential evaluations of matrix-indexed tensor pairs, covering
subadditivity over matrix sums, block splitting, shifts, reindexing invariance, sparse
matrix multiplication and reduction to single entries.
-/

module

public import P.Auxiliary.A.AttachedCopiesExpectationBoundsPart2
import P.Auxiliary.L.LocalFactorizationAndReachabilityPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open Flat (halfSupportIntegral)
variable {A B M ι ι' κ κ' : Type} [Fintype A] [Fintype B] [Fintype M] [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ']
  (F : Flat) {s G R : ℝ}

theorem kernel_pair_half_support_le (hs : 0 ≤ s) (t : Compatibility B) (u : Compatibility A) (k : B → A → ℚ) (hR : 0 ≤ R) (ht : ∀ l,
    ‖t.d l‖ ≤ R)
    (hu : ∀ l, ‖u.d l‖ ≤ R) : halfSupportIntegral (contract2 s t u k).y ≤ s + 4 * R := by
  have hy : ∀ v, dist ((contract2 s t u k).y v) (Sum.elim (fun _ => !₂[0, s]) (fun _ => 0) v) ≤ R := by
    rintro (l | l)
    · simpa [contract2, dist_eq_norm] using ht l
    · simpa [contract2, dist_eq_norm] using hu l
  have h2 : halfSupportIntegral (Sum.elim (fun _ : t.L => (!₂[0, s] : EuclideanPlane)) fun _ : u.L => (0 : EuclideanPlane)) ≤ halfSupportIntegral ![(!₂[0,
      s] : EuclideanPlane), 0] :=
    halfSupport_mono_hull _ _ fun v => subset_convexHull ℝ _ (by rcases v with _ | _; exacts [⟨0,
        rfl⟩, ⟨1, rfl⟩])
  rw [halfSupport_pair, dist_comm, BlockCalculus.dist_zero_vertical hs] at h2
  have h1 : halfSupportIntegral (contract2 s t u k).y ≤
      halfSupportIntegral (Sum.elim (fun _ : t.L => (!₂[0, s] : EuclideanPlane)) fun _ : u.L => (0 : EuclideanPlane)) + Real.pi * R :=
    halfSupport_le_of_close _ _ hR hy
  linarith [mul_le_mul_of_nonneg_right Real.pi_le_four hR]

omit [Fintype A] in
theorem Compatibility.matrix_block_norm_le {a : ι → Compatibility A} (hR : 0 ≤ R) (h : ∀ i l, ‖(a i).d l‖ ≤ R) (o) : ‖(matrixBlock a).d
    o‖ ≤ R := by
  rcases o with _ | ⟨i, l⟩
  · simpa [Compatibility.matrixBlock] using hR
  · exact h i l

variable (b : κ → Compatibility A) (a : ι → Compatibility A)

theorem matrix_pair_tensor_apply (s : ℝ) (m : Matrix κ ι ℚ) (z) : (matrixPair s b a m).T z =
    m (z (.inl none)) (z (.inr none)) * (matrixPair s b a fun _ _ => 1).T z := by
  simp only [matrixPair, WeightedTensor.up, contract2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  rcases eq_or_ne (z (.inl none)) β.1 with hb | hb
  · rcases eq_or_ne (z (.inr none)) α.1 with ha | ha
    · rw [hb, ha]; split_ifs <;> ring
    · rw [Compatibility.matrix_block_tensor_zero_of_tag_ne (z := fun l => z (.inr l)) ha]; ring
  · rw [Compatibility.matrix_block_tensor_zero_of_tag_ne (z := fun l => z (.inl l)) hb]; ring

theorem matrix_pair_eq_with_tensor (s : ℝ) (m m' : Matrix κ ι ℚ) (T : (∀ v, (matrixPair s b a m).X v) → ℚ)
    (h : ∀ z, m' (z (.inl none)) (z (.inr none)) * (matrixPair s b a fun _ _ => 1).T z = T z) :
    matrixPair s b a m' = (matrixPair s b a m).withTensor2 T := by
  have e : matrixPair s b a m' = (matrixPair s b a m).withTensor2 (matrixPair s b a m').T := rfl
  rw [e]; congr 1; funext z; exact (matrix_pair_tensor_apply b a s m' z).trans (h z)

theorem matrix_pair_upper_stack (s : ℝ) (m : Matrix κ ι ℚ) (z) : (matrixPair s b a m).UpperStack z =
    (Compatibility.matrixBlock b).UpperStack (fun l => z (.inl l)) + (Compatibility.matrixBlock a).UpperStack (fun l => z (.inr l)) - s * Real.log
        (Fintype.card A) := by
  exact (WeightedTensor.upper_stack_up _ _ z).trans ((congrArg (· + -(s * Real.log (Fintype.card A)))
    (kernel_pair_upper_stack _ _ _ _ z)).trans (by ring))

theorem matrix_pair_ex_zero : (matrixPair s b a 0).ex F G = 0 := by
  exact WeightedTensor.ex_eq_zero_of_tensor_eq_zero F G (funext fun z => by rw [matrix_pair_tensor_apply]; exact zero_mul _)

theorem matrix_pair_ex_sum_le (hs : 0 ≤ s) (m : M → Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (matrixPair s b a (∑ j, m j)).ex F G ≤ ∑ j, (matrixPair s b a (m j)).ex F G := by
  have hV : halfSupportIntegral (matrixPair s b a 0).y ≤ G := by
    refine le_trans ?_ hG
    exact kernel_pair_half_support_le hs _ _ (fun _ _ => 0) hR (Compatibility.matrix_block_norm_le hR hb) (Compatibility.matrix_block_norm_le hR ha)
  have e : matrixPair s b a (∑ j, m j) = (matrixPair s b a 0).withTensor2 (∑ j, (matrixPair s b a (m j)).T) :=
    matrix_pair_eq_with_tensor b a s 0 _ _ fun z =>
      ((congrArg (· * _) (Matrix.sum_apply _ _ _ _)).trans (Finset.sum_mul _ _ _)).trans
        ((Finset.sum_congr rfl fun j _ => (matrix_pair_tensor_apply b a s (m j) z).symm).trans (Finset.sum_apply _
            _ _).symm)
  rw [e]
  exact WeightedTensor.ex_sum_le F (matrixPair s b a 0) _ h0 hV

theorem sum_block_ex_le_matrix_pair_ex [Inhabited M] [dec : DecidableEq M] (m : Matrix κ ι ℚ) (ρ : κ → M) (γ : ι
    → M)
    (h : ∀ k i, m k i ≠ 0 → ρ k = γ i) (hs : 0 < s) :
    ∑ μ, (matrixPair s b a fun k i => if ρ k = μ then m k i else 0).ex F s ≤ (matrixPair s b a m).ex F s
        := by
  obtain rfl : dec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  let c : ∀ v, (matrixPair s b a m).X v → M := fun v => match v with
    | .inl none => fun k => ρ k
    | .inr none => fun i => γ i
    | _ => fun _ => default
  let S : Finset (matrixPair s b a m).V := {.inl none, .inr none}
  have hc : (matrixPair s b a m).LabelsAgreeOnSupport S c := by
    intro x hx u hu v hv
    have hm := h _ _ (left_ne_zero_of_mul ((matrix_pair_tensor_apply b a s m x).symm.trans_ne hx))
    have key : ∀ w ∈ S, w = .inl none ∨ w = .inr none := fun w hw =>
      (Finset.mem_insert.1 hw).imp_right Finset.mem_singleton.1
    rcases key u hu with rfl | rfl <;> rcases key v hv with rfl | rfl
    exacts [rfl, hm, hm.symm, rfl]
  have hV : s ≤ halfSupportIntegral fun v : S => (matrixPair s b a m).y v := by
    have h2 := halfSupport_mono_hull ![(!₂[0, s] : EuclideanPlane), 0] (fun v : S => (matrixPair s b a m).y v) fun j =>
      subset_convexHull ℝ _ (by
        fin_cases j
        · exact ⟨⟨.inl none, Finset.mem_insert_self _ _⟩, by simp [matrixPair, contract2, WeightedTensor.up, Compatibility.matrixBlock]⟩
        · exact ⟨⟨.inr none, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, by simp
            [matrixPair, contract2, WeightedTensor.up, Compatibility.matrixBlock]⟩)
    rwa [halfSupport_pair, dist_comm, BlockCalculus.dist_zero_vertical hs.le] at h2
  refine le_of_eq_of_le (Finset.sum_congr rfl fun μ _ => ?_)
    (WeightedTensor.sum_ex_label_slices_le F _ S c hc (Finset.mem_insert_self (Sum.inl none) _) hs hV)
  congr 1
  exact matrix_pair_eq_with_tensor b a s m _ _ fun z => by
    have h2 := matrix_pair_tensor_apply b a s m z
    split_ifs with c1 c2 c2
    · exact h2.symm
    · exact absurd c1 c2
    · exact absurd c2 c1
    · exact zero_mul _

theorem minimum_degree_ex_le (m : Matrix κ ι ℚ) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (h : ∀ k i, m k i ≠ 0 →
    e ≤ ρ k + γ i)
    (hG : 0 < G) : (matrixPair s b a fun k i => if ρ k + γ i = e then m k i else 0).ex F G ≤ (matrixPair s
        b a m).ex F G := by
  let g : ∀ v, (matrixPair s b a m).X v → ℕ := fun v => match v with
    | .inl none => fun k => ρ k
    | .inr none => fun i => γ i
    | _ => fun _ => 0
  have hg : ∀ x : (∀ v, (matrixPair s b a m).X v), ∑ v, g v (x v) = ρ (x (.inl none)) + γ (x (.inr
      none)) := by
    intro x
    erw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
    simp [g]
  have hD := BlockCalculus.truncate_filtration (matrixPair s b a m) g e fun x hx => by
    rw [hg]; rw [matrix_pair_tensor_apply] at hx; exact h _ _ (left_ne_zero_of_mul hx)
  have e' : matrixPair s b a (fun k i => if ρ k + γ i = e then m k i else 0) =
      (matrixPair s b a m).withTensor2 fun x => if ∑ v, g v (x v) = e then (matrixPair s b a m).T x else 0 :=
    matrix_pair_eq_with_tensor b a s m _ _ fun z => by
      have h1 := hg z
      have h2 := matrix_pair_tensor_apply b a s m z
      simp only [h1]
      split_ifs
      exacts [h2.symm, zero_mul _]
  rw [e']; exact WeightedTensor.filtrationScore.ex_le F hD hG

omit [Fintype A] in
theorem Compatibility.matrix_block_upper_stack_up (c : ℝ) (z) : (matrixBlock fun i => (a i).up c).UpperStack z = (matrixBlock a).UpperStack z + c := by
  classical
  simp only [Compatibility.UpperStack]
  have h : ∀ l, (matrixBlock fun i => (a i).up c).wt l (z l) = (matrixBlock a).wt l (z l) + if l = none then c
      else 0 := by
    rintro (_ | _) <;> simp [Compatibility.matrixBlock, Compatibility.up]
  have hc : (∑ l : (matrixBlock fun i => (a i).up c).L, if l = none then c else 0) = c := by
    erw [Fintype.sum_option]; simpa using fun h => (h rfl).elim
  rw [Finset.sum_congr rfl fun l _ => h l, Finset.sum_add_distrib, hc]
  simp [Compatibility.matrixBlock]
  rfl

theorem matrix_pair_ex_up (m : Matrix κ ι ℚ) (c c' : ℝ) :
    (matrixPair s (fun k => (b k).up c) (fun i => (a i).up c') m).ex F G =
      Real.exp ((c + c') / G) * (matrixPair s b a m).ex F G := by
  have ht : ∀ x, (((matrixPair s b a m).up (c + c')).withGeometry ((matrixPair s b a m).up (c + c')).y
      (fun v x => (matrixPair s (fun k => (b k).up c) (fun i => (a i).up c') m).wt v x)
      (matrixPair s (fun k => (b k).up c) (fun i => (a i).up c') m).w0).UpperStack x =
        ((matrixPair s b a m).up (c + c')).UpperStack x := by
    intro x
    refine (matrix_pair_upper_stack (fun k => (b k).up c) (fun i => (a i).up c') s m x).trans ?_
    refine Eq.trans ?_ (WeightedTensor.upper_stack_up (matrixPair s b a m) (c + c') x).symm
    refine Eq.trans ?_ (congrArg (· + (c + c')) (matrix_pair_upper_stack b a s m x).symm)
    erw [Compatibility.matrix_block_upper_stack_up, Compatibility.matrix_block_upper_stack_up]
    have key : ∀ P Q : ℝ, P + c + (Q + c') - s * Real.log (Fintype.card A) =
        P + Q - s * Real.log (Fintype.card A) + (c + c') := fun P Q => by ring
    exact key _ _
  exact (WeightedTensor.ex_eq_of_upper_stack_eq F G _ _ _ ht).trans (WeightedTensor.ex_up F _ _)

theorem matrix_pair_reaches_reindex (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (matrixPair s b a m).Reaches (matrixPair s (b ∘ f) (a ∘ e) (m.submatrix f e)) := by
  classical
  have hl : contract2 s (Compatibility.matrixBlock b) (Compatibility.matrixBlock a) (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) =
      contract2 s ((Compatibility.matrixBlock b).comap2 (Prod.map f id)) ((Compatibility.matrixBlock a).comap2 (Prod.map e id))
        (fun β α => if β.2 = α.2 then m.submatrix f e β.1 α.1 else 0) := by
    symm; apply kernel_pair_comap; intro g
    refine Fintype.sum_equiv (Equiv.prodCongr f (Equiv.refl A)) _ _ fun β => ?_
    exact Fintype.sum_equiv (Equiv.prodCongr e (Equiv.refl A)) _ _ fun α => rfl
  unfold matrixPair; rw [hl]
  exact WeightedTensor.Reaches.up (WeightedTensor.ForwardStep.commutant_bound_of_pow_sub (kernel_pair_forward_of_loc (Compatibility.matrix_block_comap_loc_reindexed b f) (Compatibility.matrix_block_comap_loc_reindexed a e) _)) _

theorem matrix_pair_ex_reindex (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (matrixPair s (b ∘ f) (a ∘ e) (m.submatrix f e)).ex F G = (matrixPair s b a m).ex F G := by
  have h := matrix_pair_reaches_reindex (b ∘ f) (a ∘ e) (s := s) (m.submatrix f e) e.symm f.symm
  simp [Function.comp_assoc, Matrix.submatrix_submatrix] at h
  exact WeightedTensor.ex_eq_of_mutual_reachability F G h (matrix_pair_reaches_reindex b a m e f)

theorem matrix_pair_ex_mul_right_le (a' : ι' → Compatibility A) (m : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').Reaches (a i)) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG :
        0 < G) :
    (matrixPair s b a' (m * q)).ex F G ≤
      (matrixPair s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  simp only [matrixPair, WeightedTensor.ex_up]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (ex_mixed_matrix_block_le F s _ a a' q h
    (fun (β : κ × A) (α : ι × A) => if β.2 = α.2 then m β.1 α.1 else 0) hR ha hG)) (Real.exp_pos
        _).le
  congr 2; funext β α; split_ifs <;> simp [Matrix.mul_apply, *]

theorem matrix_pair_ex_mul_left_le (b' : κ' → Compatibility A) (m : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ)
    (h : ∀ k' k, p k' k ≠ 0 → (b' k').Reaches (b k)) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (hG :
        0 < G) :
    (matrixPair s b' a (p * m)).ex F G ≤
      (matrixPair s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (κ × κ')) / G) := by
  classical
  simp only [matrixPair, WeightedTensor.ex_up, kernel_pair_ex_swap F G s (Compatibility.matrixBlock b'), kernel_pair_ex_swap F G s (Compatibility.matrixBlock b)]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (ex_mixed_matrix_block_le F (-s) _ b b' (fun k k' => p k'
      k)
    (fun k k' hp => h k' k hp) (fun (α : ι × A) (β : κ × A) => if β.2 = α.2 then m β.1 α.1 else 0)
        hR hb hG))
    (Real.exp_pos _).le
  congr 2; funext α β; split_ifs <;> simp [Matrix.mul_apply, mul_comm, *]

open Classical in
private theorem matrix_pair_single_eq_kernel_pair (k : κ) (i : ι) (c : ℚ) : matrixPair s b a (Matrix.single k i c) =
    (contract2 s ((Compatibility.matrixBlock b).comap2 (Prod.mk k)) ((Compatibility.matrixBlock a).comap2 (Prod.mk i)) fun β α =>
      c * if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A))) := by
  unfold matrixPair
  congr 1
  symm
  apply kernel_pair_comap
  intro f
  simp only [Fintype.sum_prod_type, Matrix.single_apply, ite_mul, zero_mul, ite_and]
  rw [Fintype.sum_eq_single k fun x hx => by simp [Ne.symm hx]]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Fintype.sum_eq_single i fun x hx => by simp [Ne.symm hx]]
  simp [Finset.sum_ite_eq]

open Classical in
theorem matrix_pair_single_reaches_pair (k : κ) (i : ι) (c : ℚ) : (matrixPair s b a (Matrix.single k i c)).Reaches (pair2
    s (b k) (a i)) := by
  rw [matrix_pair_single_eq_kernel_pair]
  exact WeightedTensor.Reaches.up (WeightedTensor.Reaches.trans (kernel_pair_smul_reaches _ _ _ _ _)
    (WeightedTensor.ForwardStep.commutant_bound_of_pow_sub (kernel_pair_forward_of_loc (Compatibility.matrix_block_comap_loc_component b k) (Compatibility.matrix_block_comap_loc_component a i) _))) _

open Classical in
theorem pair_reaches_matrix_pair_single_one (k : κ) (i : ι) : (pair2 s (b k) (a i)).Reaches (matrixPair s b a (Matrix.single
    k i 1)) := by
  rw [matrix_pair_single_eq_kernel_pair]
  simp only [one_mul]
  exact WeightedTensor.Reaches.up (WeightedTensor.ForwardStep.commutant_bound_of_pow_sub (kernel_pair_forward_of_loc (Compatibility.component_loc_matrix_block_comap b k) (Compatibility.component_loc_matrix_block_comap a i) _)) _

theorem matrix_pair_ex_le_sum_pair_ex (hs : 0 ≤ s) (m : Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤
    R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (matrixPair s b a m).ex F G ≤ ∑ k, ∑ i, (pair2 s (b k) (a i)).ex F G := by
  classical
  have hm : m = ∑ p : κ × ι, Matrix.single p.1 p.2 (m p.1 p.2) := by
    rw [Fintype.sum_prod_type]; exact Matrix.matrix_eq_sum_single m
  calc (matrixPair s b a m).ex F G
      ≤ ∑ p : κ × ι, (matrixPair s b a (Matrix.single p.1 p.2 (m p.1 p.2))).ex F G := by
        conv_lhs => rw [hm]
        exact matrix_pair_ex_sum_le F b a hs _ hR hb ha hG h0
    _ ≤ ∑ p : κ × ι, (pair2 s (b p.1) (a p.2)).ex F G :=
        Finset.sum_le_sum fun p _ => WeightedTensor.Reaches.ex_le F (matrix_pair_single_reaches_pair b a p.1 p.2 _) h0
    _ = _ := Fintype.sum_prod_type _

theorem pair_ex_up (t u : Compatibility A) (c c' : ℝ) :
    (pair2 s (t.up c) (u.up c')).ex F G = Real.exp ((c + c') / G) * (pair2 s t u).ex F G := by
  simp only [pair2, kernel_pair_up, WeightedTensor.ex_up]; ring

end AuxiliaryTheory.PlanarValuation
