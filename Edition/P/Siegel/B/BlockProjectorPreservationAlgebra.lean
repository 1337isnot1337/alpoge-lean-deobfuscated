/- Reading edition
Develops preservation of block projectors by linear maps on matrices, commutator
stabilizers, entry bounds and subring closure, and expresses preservation by explicit
polynomial equations with bounded linear constraints.
-/

import P.Siegel.E.ExponentialChartGermCounting

set_option autoImplicit false

noncomputable section
namespace Siegel2.Count2.flagWeightsSatisfy
open Matrix

section ring
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℂ 𝒜]

def PrimeFieldClosure2 (φ : 𝒜 →ₗ[ℂ] 𝒜) (U : 𝒜) : Prop := ∀ Y,
  (U * Y * (1 - U) = 0 → U * φ Y * (1 - U) = 0) ∧
  (U * Y = 0 ∧ Y * (1 - U) = 0 → U * φ Y = 0 ∧ φ Y * (1 - U) = 0)

def derivationDefect2 (φ : 𝒜 →ₗ[ℂ] 𝒜) : 𝒜 →ₗ[ℂ] 𝒜 →ₗ[ℂ] 𝒜 :=
  LinearMap.mk₂ ℂ (fun N Y => φ (N * Y - Y * N) - (N * φ Y - φ Y * N))
    (fun N N' Y => by simp only [add_mul, mul_add, map_sub, map_add]; abel)
    (fun a N Y => by simp only [smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_sub])
    (fun N Y Y' => by simp only [add_mul, mul_add, map_sub, map_add]; abel)
    (fun a N Y => by simp only [smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_sub])

theorem stabilizerCommutator_apply (φ : 𝒜 →ₗ[ℂ] 𝒜) (N Y : 𝒜) :
    derivationDefect2 φ N Y = φ (N * Y - Y * N) - (N * φ Y - φ Y * N) := rfl

theorem cellsFromWires {x : 𝒜} (h : x + x = 0) : x = 0 := by
  have : x = (2⁻¹ : ℂ) • (x + x) := by
    rw [← two_smul ℂ x, smul_smul]
    norm_num
  rw [this, h, smul_zero]

theorem preserves_sub_nilpotent (φ : 𝒜 →ₗ[ℂ] 𝒜) (U E : 𝒜) (hE : E * E = 0) (hKSpec3 : U * E = E) (hEU : E * U = 0)
    (hc : ∀ Y, derivationDefect2 φ E Y = 0) (h : PrimeFieldClosure2 φ U) : PrimeFieldClosure2 φ (U - E) := by
  have hb : ∀ Y, φ (E * Y - Y * E) = E * φ Y - φ Y * E := fun Y => sub_eq_zero.1 (hc Y)
  have h1 : ∀ Y, φ (E * Y * E) = E * φ Y * E := by
    intro Y
    have a := hb (E * Y - Y * E)
    have e : E * (E * Y - Y * E) - (E * Y - Y * E) * E = -(E * Y * E + E * Y * E) := by
      linear_combination (norm := noncomm_ring) hE * Y + Y * hE
    rw [e, map_neg, map_add, hb] at a
    refine sub_eq_zero.1 (cellsFromWires ?_)
    linear_combination (norm := noncomm_ring) -a - hE * φ Y - φ Y * hE
  have h2 : ∀ Y, φ ((1 - E) * Y * (1 + E)) = (1 - E) * φ Y * (1 + E) := by
    intro Y
    have e : (1 - E) * Y * (1 + E) = Y - (E * Y - Y * E) - E * Y * E := by noncomm_ring
    rw [e, map_sub, map_sub, hb, h1]
    noncomm_ring
  have e1 : U - E = U * (1 - E) := by linear_combination (norm := noncomm_ring) hKSpec3
  have e2 : 1 - (U - E) = (1 + E) * (1 - U) := by linear_combination (norm := noncomm_ring) hEU
  intro Y
  obtain ⟨a, b⟩ := h ((1 - E) * Y * (1 + E))
  rw [h2] at a b
  rw [e2, e1]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := a (by linear_combination (norm := noncomm_ring) k)
    linear_combination (norm := noncomm_ring) this
  · obtain ⟨b1, b2⟩ := b ⟨by linear_combination (norm := noncomm_ring) k.1 * (1 + E),
      by linear_combination (norm := noncomm_ring) (1 - E) * k.2⟩
    exact ⟨by linear_combination (norm := noncomm_ring) b1 * (1 - E) + U * (1 - E) * φ Y * hE,
      by linear_combination (norm := noncomm_ring) (1 + E) * b2 + hE * (φ Y * (1 + E) * (1 - U))⟩

theorem preserves_involution_image (φ : 𝒜 →ₗ[ℂ] 𝒜) (σ : 𝒜 →+* 𝒜) (hσ : ∀ Y, σ (σ Y) = Y) (hφ : ∀ Y, φ (σ Y) = σ (φ Y))
    (U : 𝒜) (h : PrimeFieldClosure2 φ U) : PrimeFieldClosure2 φ (σ U) := by
  intro Y
  obtain ⟨a, b⟩ := h (σ Y)
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := congrArg σ (a (by simpa [hσ] using congrArg σ k))
    simpa [hσ, hφ] using this
  · obtain ⟨b1, b2⟩ := b ⟨by simpa [hσ] using congrArg σ k.1, by simpa [hσ] using congrArg σ k.2⟩
    exact ⟨by simpa [hσ, hφ] using congrArg σ b1, by simpa [hσ, hφ] using congrArg σ b2⟩

theorem commutator_vanishes_of_two_projectors (φ : 𝒜 →ₗ[ℂ] 𝒜) (U U' G N : 𝒜) (hU : U * U = U) (hU' : U' * U' = U')
    (ha : 1 + N = (1 - U) * G * U') (hb : 1 - N = -((1 - U') * G * U)) (h : PrimeFieldClosure2 φ U) (h' : PrimeFieldClosure2 φ U')
    (Y : 𝒜) : derivationDefect2 φ N Y = 0 := by
  have u1 : U * (1 + N) = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) -(hU * (G * U'))
  have hOneSubNMulOneSubUZero : (1 - N) * (1 - U) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) ((1 - U') * G) * hU
  have hUPrimeMulOneSubNZero : U' * (1 - N) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) hU' * (G * U)
  have u4 : (1 + N) * (1 - U') = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) -(((1 - U) * G) * hU')
  obtain ⟨p1, p2⟩ := (h ((1 + N) * Y * (1 - N))).2
    ⟨by linear_combination (norm := noncomm_ring) u1 * (Y * (1 - N)),
      by linear_combination (norm := noncomm_ring) ((1 + N) * Y) * hOneSubNMulOneSubUZero⟩
  obtain ⟨hConjugateLeft, hConjugateRight⟩ := (h' ((1 - N) * Y * (1 + N))).2
    ⟨by linear_combination (norm := noncomm_ring) hUPrimeMulOneSubNZero * (Y * (1 + N)),
      by linear_combination (norm := noncomm_ring) ((1 - N) * Y) * u4⟩
  have r1 := (h ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N))).1 (by
    linear_combination (norm := noncomm_ring) u1 * (Y * (1 + N) * (1 - U)) + (U * (1 - N) * Y) * hOneSubNMulOneSubUZero)
  have r2 := (h' ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N))).1 (by
    linear_combination (norm := noncomm_ring) hUPrimeMulOneSubNZero * (Y * (1 - N) * (1 - U')) + (U' * (1 + N) * Y) * u4)
  have e1 : φ Y + φ Y + φ Y + φ Y = φ ((1 + N) * Y * (1 - N)) + φ ((1 - N) * Y * (1 + N)) +
      φ ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N)) := by
    simp only [← map_add]
    congr 1
    noncomm_ring
  have e2 : φ (N * Y - Y * N) + φ (N * Y - Y * N) =
      φ ((1 + N) * Y * (1 - N)) - φ ((1 - N) * Y * (1 + N)) := by
    rw [← map_add, ← map_sub]
    congr 1
    noncomm_ring
  generalize φ ((1 + N) * Y * (1 - N)) = TraceOrthogonalAndProjectionBounds at *
  generalize φ ((1 - N) * Y * (1 + N)) = MatrixSubspaceSizeProperties at *
  generalize φ ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N)) = corrTerm at *
  have a1 : (1 - N) * TraceOrthogonalAndProjectionBounds = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) -(((1 - U') * G) * p1)
  have a2 : TraceOrthogonalAndProjectionBounds * (1 + N) = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) p2 * (G * U')
  have b1 : (1 + N) * MatrixSubspaceSizeProperties = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) ((1 - U) * G) * hConjugateLeft
  have b2 : MatrixSubspaceSizeProperties * (1 - N) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) -(hConjugateRight * (G * U))
  have c1 : (1 - N) * corrTerm * (1 + N) = 0 := by
    rw [ha, hb]; linear_combination (norm := noncomm_ring) -(((1 - U') * G) * r1 * (G * U'))
  have c2 : (1 + N) * corrTerm * (1 - N) = 0 := by
    rw [ha, hb]; linear_combination (norm := noncomm_ring) -(((1 - U) * G) * r2 * (G * U))
  have hCommutatorZero : N * corrTerm - corrTerm * N = 0 := cellsFromWires (by linear_combination (norm := noncomm_ring) c2 - c1)
  refine cellsFromWires (cellsFromWires ?_)
  rw [stabilizerCommutator_apply]
  linear_combination (norm := noncomm_ring) e2 + e2 - N * e1 + e1 * N + a1 + a2 - b1 - b2 - hCommutatorZero

theorem corner_invariant_iff_offDiagonal_zero (φ : 𝒜 →ₗ[ℂ] 𝒜) (U : 𝒜) (hU : U * U = U) : PrimeFieldClosure2 φ U ↔
    ∀ Y, U * φ (Y - U * Y * (1 - U)) * (1 - U) = 0 ∧ U * φ ((1 - U) * Y * U) = 0 ∧
      φ ((1 - U) * Y * U) * (1 - U) = 0 := by
  refine ⟨fun h Y => ⟨(h _).1 ?_, (h _).2 ⟨?_, ?_⟩⟩, fun h Y => ⟨fun k => ?_, fun k => ?_⟩⟩
  · linear_combination (norm := noncomm_ring) -(hU * (Y * (1 - U) * (1 - U))) - (U * Y) * hU
  · linear_combination (norm := noncomm_ring) -(hU * (Y * U))
  · linear_combination (norm := noncomm_ring) -(((1 - U) * Y) * hU)
  · have := (h Y).1
    rwa [k, sub_zero] at this
  · have e : (1 - U) * Y * U = Y := by linear_combination (norm := noncomm_ring) -(k.1 * U) - k.2
    have := (h Y).2
    rwa [e] at this

end ring

section mat
variable {n : Type} [Fintype n] [DecidableEq n]

def tensorApply2 (d : (n × n) × (n × n) → ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Y := Matrix.of fun i j => ∑ q : n × n, d ((i, j), q) * Y q.1 q.2
  map_add' Y Y' := by
    ext i j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a Y := by
    ext i j
    simp [Finset.mul_sum, mul_left_comm]

theorem matrix_induction (P : Matrix n n ℂ → Prop) (hAdd2 : ∀ Y Y', P Y → P Y' → P (Y + Y'))
    (hSmul7 : ∀ (a : ℂ) Y, P Y → P (a • Y)) (h0 : P 0) (h : ∀ q : n × n, P (single q.1 q.2 1))
    (Y : Matrix n n ℂ) : P Y := by
  refine Matrix.induction_on' Y h0 hAdd2 fun i j x => ?_
  have := hSmul7 x _ (h (i, j))
  rwa [Matrix.smul_single, smul_eq_mul, mul_one] at this

def Control (A : Matrix n n ℂ) (x : ℝ) : Prop := 0 ≤ x ∧ ∀ i j, ‖A i j‖ ≤ x

omit [DecidableEq n] in
theorem Control.mul {A B : Matrix n n ℂ} {x y : ℝ} (h : Control A x) (h' : Control B y) :
    Control (A * B) (Fintype.card n * (x * y)) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h.1 h'.1), fun i j => ?_⟩
  rw [Matrix.mul_apply]
  calc _ ≤ ∑ k, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : n, x * y := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_mul (h.2 i k) (h'.2 k j) (norm_nonneg _) h.1
    _ = _ := by simp

omit [Fintype n] [DecidableEq n] in
theorem Control.sub2 {A B : Matrix n n ℂ} {x y : ℝ} (h : Control A x) (h' : Control B y) : Control (A - B) (x + y) :=
  ⟨add_nonneg h.1 h'.1, fun i j => (norm_sub_le _ _).trans (add_le_add (h.2 i j) (h'.2 i j))⟩

omit [DecidableEq n] in
theorem Control.tensorApply {d : (n × n) × (n × n) → ℂ} {Y : Matrix n n ℂ} {T y : ℝ} (hT : 0 ≤ T)
    (hd : ∀ e, ‖d e‖ ≤ T) (h : Control Y y) : Control (tensorApply2 d Y) (Fintype.card (n × n) * (T * y)) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hT h.1), fun i j => ?_⟩
  calc _ ≤ ∑ q : n × n, ‖d ((i, j), q) * Y q.1 q.2‖ := norm_sum_le _ _
    _ ≤ ∑ _q : n × n, T * y := Finset.sum_le_sum fun q _ => by
        rw [norm_mul]
        exact mul_le_mul (hd _) (h.2 _ _) (norm_nonneg _) hT
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

omit [Fintype n] [DecidableEq n] in
theorem entry_bound_one_of_zero_one {A : Matrix n n ℂ} (h : ∀ i j, A i j = 0 ∨ A i j = 1) : Control A 1 :=
  ⟨zero_le_one, fun i j => by rcases h i j with e | e <;> simp [e]⟩

omit [Fintype n] in
theorem single_entry_zero_or_one (q : n × n) (i j : n) :
    (single q.1 q.2 1 : Matrix n n ℂ) i j = 0 ∨ (single q.1 q.2 1 : Matrix n n ℂ) i j = 1 := by
  rw [Matrix.single_apply]
  split_ifs <;> simp

omit [Fintype n] in
theorem one_entry_zero_or_one (i j : n) : (1 : Matrix n n ℂ) i j = 0 ∨ (1 : Matrix n n ℂ) i j = 1 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

theorem commutator_single_entry_bound {d : (n × n) × (n × n) → ℂ} {N : Matrix n n ℂ} {T b : ℝ} (hT : 0 ≤ T)
    (hd : ∀ e, ‖d e‖ ≤ T) (h : Control N b) (q : n × n) (i j : n) :
    ‖derivationDefect2 (tensorApply2 d) N (single q.1 q.2 1) i j‖ ≤ 4 * Fintype.card (n × n) * Fintype.card n * b * T := by
  have hY := entry_bound_one_of_zero_one (single_entry_zero_or_one q)
  have := (((h.mul hY).sub2 (hY.mul h)).tensorApply hT hd).sub2
    ((h.mul (hY.tensorApply hT hd)).sub2 ((hY.tensorApply hT hd).mul h))
  exact (this.2 i j).trans_eq (by ring)

variable {X : Type} (𝓡 : Subring (X → ℂ))

def BoundedEntries (A : X → Matrix n n ℂ) : Prop := ∀ i j, (fun x => A x i j) ∈ 𝓡

variable {𝓡}

omit [DecidableEq n] in
theorem BoundedEntries.mul {A B : X → Matrix n n ℂ} (h : BoundedEntries 𝓡 A) (h' : BoundedEntries 𝓡 B) : BoundedEntries 𝓡 fun x => A x * B x := by
  intro i j
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun k _ => mul_mem (h i k) (h' k j)
  convert this using 1
  funext x
  simp [Matrix.mul_apply]

omit [Fintype n] [DecidableEq n] in
theorem BoundedEntries.sub2 {A B : X → Matrix n n ℂ} (h : BoundedEntries 𝓡 A) (h' : BoundedEntries 𝓡 B) : BoundedEntries 𝓡 fun x => A x - B x :=
  fun i j => sub_mem (h i j) (h' i j)

omit [DecidableEq n] in
theorem BoundedEntries.tensorApply {d : X → (n × n) × (n × n) → ℂ} {Y : X → Matrix n n ℂ}
    (hd : ∀ e, (fun x => d x e) ∈ 𝓡) (h : BoundedEntries 𝓡 Y) : BoundedEntries 𝓡 fun x => tensorApply2 (d x) (Y x) := by
  intro i j
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun (q : n × n) _ => mul_mem (hd ((i, j), q)) (h q.1 q.2)
  convert this using 1
  funext x
  simp [tensorApply2]

omit [Fintype n] [DecidableEq n] in
theorem entries_in_subring_of_zero_one {A : Matrix n n ℂ} (h : ∀ i j, A i j = 0 ∨ A i j = 1) : BoundedEntries 𝓡 fun _ => A := by
  intro i j
  rcases h i j with e | e <;> simp only [e]
  · exact zero_mem 𝓡
  · exact one_mem 𝓡

end mat

variable {g K : ℕ}

abbrev DoubleFin (g : ℕ) := Fin g ⊕ Fin g
abbrev TensorIndex2 (g : ℕ) := (DoubleFin g × DoubleFin g) × (DoubleFin g × DoubleFin g)

def upperRightBlock2 : Matrix (Fin g) (Fin g) ℂ →ₗ[ℂ] Matrix (DoubleFin g) (DoubleFin g) ℂ where
  toFun s := fromBlocks 0 s 0 0
  map_add' s t := by simp [fromBlocks_add]
  map_smul' a s := by simp [fromBlocks_smul]

def periodMatrix3 (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (DoubleFin g) (DoubleFin g) ℂ := fromBlocks 1 (-τ) 0 0

theorem upperBlock_apply (s : Matrix (Fin g) (Fin g) ℂ) : upperRightBlock2 s = fromBlocks 0 s 0 0 := rfl

theorem blockProjector_add (τ s : Matrix (Fin g) (Fin g) ℂ) : periodMatrix3 (τ + s) = periodMatrix3 τ - upperRightBlock2 s := by
  rw [eq_sub_iff_add_eq, periodMatrix3, periodMatrix3, upperBlock_apply, fromBlocks_add]
  simp

theorem blockProjector_mul_blockProjector (τ σ : Matrix (Fin g) (Fin g) ℂ) : periodMatrix3 τ * periodMatrix3 σ = periodMatrix3 σ := by
  simp [periodMatrix3, fromBlocks_multiply]

theorem blockProjector_mul_upperBlock (τ s : Matrix (Fin g) (Fin g) ℂ) : periodMatrix3 τ * upperRightBlock2 s = upperRightBlock2 s := by
  simp [periodMatrix3, upperBlock_apply, fromBlocks_multiply]

theorem upperBlock_mul_blockProjector (τ s : Matrix (Fin g) (Fin g) ℂ) : upperRightBlock2 s * periodMatrix3 τ = 0 := by
  simp [periodMatrix3, upperBlock_apply, fromBlocks_multiply]

theorem upperBlock_mul_upperBlock (s t : Matrix (Fin g) (Fin g) ℂ) : upperRightBlock2 s * upperRightBlock2 t = 0 := by
  simp [upperBlock_apply, fromBlocks_multiply]

theorem blockProjector_zero_entry (i j : DoubleFin g) : periodMatrix3 (0 : Matrix (Fin g) (Fin g) ℂ) i j = 0 ∨
    periodMatrix3 (0 : Matrix (Fin g) (Fin g) ℂ) i j = 1 := by
  rcases i with i | i <;> rcases j with j | j
  · exact one_entry_zero_or_one i j
  all_goals simp [periodMatrix3]

theorem upperBlock_entry_bound {s : Matrix (Fin g) (Fin g) ℂ} {x : ℝ} (h : Control s x) : Control (upperRightBlock2 s) x := by
  refine ⟨h.1, ?_⟩
  rintro (i | i) (j | j) <;> simp [upperBlock_apply, h.1, h.2]

theorem upperBlock_entries_in_subring {X : Type} {𝓡 : Subring (X → ℂ)} {s : X → Matrix (Fin g) (Fin g) ℂ} (h : BoundedEntries 𝓡 s) :
    BoundedEntries 𝓡 fun x => upperRightBlock2 (s x) := by
  rintro (i | i) (j | j)
  · exact zero_mem 𝓡
  · exact h i j
  · exact zero_mem 𝓡
  · exact zero_mem 𝓡

theorem exists_inverse_bounded (y : Matrix (Fin g) (Fin g) ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ y *ᵥ m) :
    ∃ y' : Matrix (Fin g) (Fin g) ℝ, y * y' = 1 ∧ y' * y = 1 ∧ ∀ a b, |y' a b| ≤ 1 / c := by
  have hs : ∀ (m : Fin g → ℝ) a, c * m a ^ 2 ≤ m ⬝ᵥ y *ᵥ m := fun m a =>
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun a => m a ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)) hc.le).trans (h m)
  have hDetUnit : IsUnit y.det := by
    refine Ne.isUnit fun h0 => ?_
    obtain ⟨m, hm, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hm
    funext a
    have := hs m a
    rw [hz, dotProduct_zero] at this
    have h2 : m a ^ 2 ≤ 0 := by
      by_contra h3
      nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
  refine ⟨y⁻¹, mul_nonsing_inv y hDetUnit, nonsing_inv_mul y hDetUnit, fun a b => ?_⟩
  have e : (y⁻¹ *ᵥ Pi.single b 1) ⬝ᵥ y *ᵥ (y⁻¹ *ᵥ Pi.single b 1) = y⁻¹ b b := by
    rw [mulVec_mulVec, mul_nonsing_inv y hDetUnit, one_mulVec, dotProduct_single]
    simp
  have h1 := hs (y⁻¹ *ᵥ Pi.single b 1) a
  have h2 := hs (y⁻¹ *ᵥ Pi.single b 1) b
  rw [e] at h1 h2
  simp only [mulVec_single_one, col_apply] at h1 h2
  have h3 : c * y⁻¹ b b ≤ 1 := by
    by_contra h4
    have : 0 < y⁻¹ b b := by
      by_contra h5
      nlinarith
    nlinarith
  rw [le_div_iff₀ hc, ← abs_of_pos hc, ← abs_mul, ← sq_le_one_iff_abs_le_one]
  nlinarith

theorem exists_bounded_commutator_representative (d : TensorIndex2 g → ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : ℝ) (hc : 0 < c)
    (hReLe2 : ∀ a b, |(τ a b).re| ≤ 1)
    (hImPosDef : ∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m)
    (h : PrimeFieldClosure2 (tensorApply2 fun e => (d e : ℂ)) (periodMatrix3 τ)) :
    ∃ N, Control N (1 + Fintype.card (DoubleFin g) * (Fintype.card (DoubleFin g) * (3 * (1 / c)) * 2)) ∧
      ∀ Y, derivationDefect2 (tensorApply2 fun e => (d e : ℂ)) (upperRightBlock2 τ) Y = derivationDefect2 (tensorApply2 fun e => (d e : ℂ)) N Y := by
  obtain ⟨y', h1, h2, h3⟩ := exists_inverse_bounded _ c hc hImPosDef
  let x : Matrix (Fin g) (Fin g) ℂ := (τ.map Complex.re).map Complex.ofRealHom
  let H : Matrix (Fin g) (Fin g) ℂ := Complex.I • (τ.map Complex.im).map Complex.ofRealHom
  let H' : Matrix (Fin g) (Fin g) ℂ := (-Complex.I) • y'.map Complex.ofRealHom
  have hH : H * H' = 1 := by
    simp only [H, H', smul_mul_assoc, mul_smul_comm, smul_smul, ← Matrix.map_mul, h1]
    simp
  have hHLeftInverse : H' * H = 1 := by
    simp only [H, H', smul_mul_assoc, mul_smul_comm, smul_smul, ← Matrix.map_mul, h2]
    simp
  have e1 : τ = x + H := by
    ext a b
    simp [x, H, mul_comm Complex.I]
  have e2 : (starRingEnd ℂ).mapMatrix (periodMatrix3 τ) = periodMatrix3 (x + -H) := by
    ext (a | a) (b | b)
    · simp [periodMatrix3, one_apply, apply_ite]
    · apply Complex.ext <;> simp [periodMatrix3, x, H]
    · simp [periodMatrix3]
    · simp [periodMatrix3]
  have h' := preserves_involution_image _ (starRingEnd ℂ).mapMatrix (fun Y => by ext a b; simp)
    (fun Y => by ext a b; simp [tensorApply2]) _ h
  rw [e2] at h'
  let G : Matrix (DoubleFin g) (DoubleFin g) ℂ := fromBlocks 0 0 H' 0
  have g1 : upperRightBlock2 H * G = periodMatrix3 0 := by simp [G, periodMatrix3, upperBlock_apply, fromBlocks_multiply, hH]
  have g2 : G * upperRightBlock2 H = 1 - periodMatrix3 0 := by
    rw [eq_sub_iff_add_eq, ← fromBlocks_one]
    simp [G, periodMatrix3, upperBlock_apply, fromBlocks_multiply, hHLeftInverse, fromBlocks_add]
  have hZeroX := blockProjector_mul_blockProjector 0 x
  have hXZero := blockProjector_mul_blockProjector x 0
  have hZeroH := blockProjector_mul_upperBlock 0 H
  have hz := commutator_vanishes_of_two_projectors _ (periodMatrix3 τ) (periodMatrix3 (x + -H)) G ((1 - periodMatrix3 x) * G * periodMatrix3 x + upperRightBlock2 H) (blockProjector_mul_blockProjector _ _) (blockProjector_mul_blockProjector _ _)
    (by
      rw [e1, blockProjector_add, blockProjector_add, map_neg]
      linear_combination (norm := noncomm_ring)
        -((1 - periodMatrix3 x) * g2) - g1 * (periodMatrix3 x + upperRightBlock2 H) - hZeroX - hXZero - hZeroH)
    (by
      rw [e1, blockProjector_add, blockProjector_add, map_neg]
      linear_combination (norm := noncomm_ring)
        -((1 - periodMatrix3 x) * g2) - g1 * (periodMatrix3 x - upperRightBlock2 H) - hZeroX - hXZero + hZeroH) h h'
  have hXBoundOne : Control (upperRightBlock2 x) 1 := upperBlock_entry_bound ⟨zero_le_one, fun a b => by simpa [x] using hReLe2 a b⟩
  have hXBoundTwo : Control (periodMatrix3 x) (1 + 1) := by
    rw [← zero_add x, blockProjector_add]
    exact (entry_bound_one_of_zero_one blockProjector_zero_entry).sub2 hXBoundOne
  have bG : Control G (1 / c) := by
    refine ⟨by positivity, ?_⟩
    rintro (a | a) (b | b)
    · simp [G, hc.le]
    · simp [G, hc.le]
    · simpa [G, H'] using h3 a b
    · simp [G, hc.le]
  refine ⟨upperRightBlock2 x - (1 - periodMatrix3 x) * G * periodMatrix3 x, ?_, fun Y => ?_⟩
  · have := hXBoundOne.sub2 (((((entry_bound_one_of_zero_one one_entry_zero_or_one).sub2 hXBoundTwo)).mul bG).mul hXBoundTwo)
    convert this using 1
    ring
  · have : upperRightBlock2 τ = (upperRightBlock2 x - (1 - periodMatrix3 x) * G * periodMatrix3 x) + ((1 - periodMatrix3 x) * G * periodMatrix3 x + upperRightBlock2 H) := by
      rw [e1, map_add]
      abel
    rw [this, map_add, LinearMap.add_apply, hz, add_zero]

theorem quadraticSum_eq_sum_smul (w : Fin K → Fin g → ℤ) (s : Fin K → ℂ) :
    tau2 w s = ∑ j, s j • Matrix.of fun a b => (w j a : ℂ) * (w j b : ℂ) := by
  ext a b
  simp [tau2, Matrix.sum_apply]

theorem tau_add (w : Fin K → Fin g → ℤ) (s t : Fin K → ℂ) : tau2 w (s + t) = tau2 w s + tau2 w t := by
  simp only [quadraticSum_eq_sum_smul, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem exists_bounded_stabilizer_equations (w : Fin K → Fin g → ℤ) (c : ℝ) (hc : 0 < c) : ∃ c₁ : ℝ, 1 ≤ c₁ ∧
    ∀ (d : TensorIndex2 g → ℤ) (T : ℝ), 1 ≤ T → (∀ e, |(d e : ℝ)| ≤ T) → ∃ A : TensorIndex2 g → Fin K → ℤ,
      (∀ k j, |(A k j : ℝ)| ≤ c₁ * T) ∧
      (∀ s ζ, ratio_scalar_descends A s = 0 → PrimeFieldClosure2 (tensorApply2 fun e => (d e : ℂ)) (periodMatrix3 (tau2 w ζ)) →
        PrimeFieldClosure2 (tensorApply2 fun e => (d e : ℂ)) (periodMatrix3 (tau2 w (ζ + s)))) ∧
      ∀ ζ, (∀ a b, |(tau2 w ζ a b).re| ≤ 1) →
        (∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ (tau2 w ζ).map Complex.im *ᵥ m) →
        PrimeFieldClosure2 (tensorApply2 fun e => (d e : ℂ)) (periodMatrix3 (tau2 w ζ)) → ‖ratio_scalar_descends A ζ‖ ≤ c₁ * T := by
  let W : Fin K → Matrix (Fin g) (Fin g) ℂ := fun j => Matrix.of fun a b => (w j a : ℂ) * (w j b : ℂ)
  obtain ⟨b₁, hb₁, hW⟩ : ∃ b₁ : ℝ, 0 ≤ b₁ ∧ ∀ j a b, ‖W j a b‖ ≤ b₁ :=
    ⟨‖fun p : Fin K × Fin g × Fin g => W p.1 p.2.1 p.2.2‖, norm_nonneg _, fun j a b =>
      norm_le_pi_norm (fun p : Fin K × Fin g × Fin g => W p.1 p.2.1 p.2.2) (j, a, b)⟩
  obtain ⟨b₂, hb₂, hBTwoBound⟩ : ∃ b₂ : ℝ, 0 ≤ b₂ ∧
    1 + Fintype.card (DoubleFin g) * (Fintype.card (DoubleFin g) * (3 * (1 / c)) * 2) = b₂ := ⟨_, by positivity, rfl⟩
  obtain ⟨n₀, hn₀, en⟩ : ∃ n₀ : ℝ, 0 ≤ n₀ ∧
    4 * Fintype.card (DoubleFin g × DoubleFin g) * Fintype.card (DoubleFin g) = n₀ := ⟨_, by positivity, rfl⟩
  have p1 : 0 ≤ n₀ * b₁ := by positivity
  have p2 : 0 ≤ n₀ * b₂ := by positivity
  refine ⟨1 + n₀ * b₁ + n₀ * b₂, by linarith, fun d T hT hd => ?_⟩
  have hTNonneg : 0 ≤ T := by linarith
  have hd' : ∀ e, ‖(d e : ℂ)‖ ≤ T := fun e => by simpa [Complex.norm_intCast] using hd e
  have hint : ∀ (k : TensorIndex2 g) j, ∃ z : ℤ, (z : ℂ) =
      derivationDefect2 (tensorApply2 fun e => (d e : ℂ)) (upperRightBlock2 (W j)) (single k.1.1 k.1.2 1) k.2.1 k.2.2 := by
    intro k j
    let 𝓡 : Subring (Unit → ℂ) := (Int.castRingHom (Unit → ℂ)).range
    have a1 : BoundedEntries 𝓡 fun _ => upperRightBlock2 (W j) := upperBlock_entries_in_subring fun a b => ⟨w j a * w j b, by funext u; simp [W]⟩
    have a2 : BoundedEntries 𝓡 fun _ => (single k.1.1 k.1.2 1 : Matrix (DoubleFin g) (DoubleFin g) ℂ) := entries_in_subring_of_zero_one (single_entry_zero_or_one k.1)
    have a3 : ∀ e, (fun _ : Unit => (d e : ℂ)) ∈ 𝓡 := fun e => ⟨d e, rfl⟩
    obtain ⟨z, hz⟩ := (BoundedEntries.tensorApply a3 ((a1.mul a2).sub2 (a2.mul a1))).sub2
      ((a1.mul (BoundedEntries.tensorApply a3 a2)).sub2 ((BoundedEntries.tensorApply a3 a2).mul a1)) k.2.1 k.2.2
    exact ⟨z, congrFun hz ()⟩
  choose A hA using hint
  have hl : ∀ s k, ratio_scalar_descends A s k =
      derivationDefect2 (tensorApply2 fun e => (d e : ℂ)) (upperRightBlock2 (tau2 w s)) (single k.1.1 k.1.2 1) k.2.1 k.2.2 := by
    intro s k
    simp only [ratio_scalar_descends, hA, quadraticSum_eq_sum_smul, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨A, fun k j => ?_, fun s ζ hs h => ?_, fun ζ h1 h2 h3 => ?_⟩
  · have := commutator_single_entry_bound hTNonneg hd' (upperBlock_entry_bound (s := W j) ⟨hb₁, hW j⟩) k.1 k.2.1 k.2.2
    rw [← hA, Complex.norm_intCast, en] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) hTNonneg)
  · rw [tau_add, blockProjector_add]
    refine preserves_sub_nilpotent _ _ _ (upperBlock_mul_upperBlock _ _) (blockProjector_mul_upperBlock _ _) (upperBlock_mul_blockProjector _ _) ?_ h
    refine matrix_induction _ (fun Y Y' a b => by rw [map_add, a, b, add_zero])
      (fun a Y b => by rw [map_smul, b, smul_zero]) (map_zero _) fun q => ?_
    ext i j
    exact (hl s (q, (i, j))).symm.trans (congrFun hs _)
  · obtain ⟨N, hN, e⟩ := exists_bounded_commutator_representative d _ c hc h1 h2 h3
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    rw [hl, e]
    have := commutator_single_entry_bound hTNonneg hd' hN k.1 k.2.1 k.2.2
    rw [en, hBTwoBound] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) hTNonneg)

theorem exists_polynomials_defining_preservation (w : Fin K → Fin g → ℤ) :
    ∃ R : Fin 3 × TensorIndex2 g → MvPolynomial (TensorIndex2 g ⊕ Fin K) ℂ,
      ∀ d ζ, IsTranslationBound R d ζ ↔ PrimeFieldClosure2 (tensorApply2 d) (periodMatrix3 (tau2 w ζ)) := by
  let ev : MvPolynomial (TensorIndex2 g ⊕ Fin K) ℂ →+* ((TensorIndex2 g → ℂ) × (Fin K → ℂ) → ℂ) :=
    RingHom.pi fun x => MvPolynomial.eval (Sum.elim x.1 x.2)
  have a0 : ∀ e, (fun x : (TensorIndex2 g → ℂ) × (Fin K → ℂ) => x.1 e) ∈ ev.range := fun e =>
    ⟨MvPolynomial.X (Sum.inl e), by funext x; simp [ev]⟩
  have a1 : BoundedEntries ev.range fun x => periodMatrix3 (tau2 w x.2) := by
    have : BoundedEntries ev.range fun x => periodMatrix3 0 - upperRightBlock2 (tau2 w x.2) := (entries_in_subring_of_zero_one blockProjector_zero_entry).sub2 (upperBlock_entries_in_subring fun a b =>
      ⟨∑ j, MvPolynomial.X (Sum.inr j) * MvPolynomial.C ((w j a : ℂ) * (w j b : ℂ)), by
        funext x
        simp [ev, tau2]⟩)
    simpa only [← blockProjector_add, zero_add] using this
  have a2 := (entries_in_subring_of_zero_one one_entry_zero_or_one).sub2 a1
  have a3 : ∀ q : DoubleFin g × DoubleFin g, BoundedEntries ev.range fun _ => (single q.1 q.2 1 : Matrix (DoubleFin g) (DoubleFin g) ℂ) :=
    fun q => entries_in_subring_of_zero_one (single_entry_zero_or_one q)
  choose hRPos6 h0 using fun k : TensorIndex2 g =>
    (a1.mul (BoundedEntries.tensorApply a0 ((a3 k.1).sub2 ((a1.mul (a3 k.1)).mul a2)))).mul a2 k.2.1 k.2.2
  choose liftElem h1 using fun k : TensorIndex2 g => a1.mul (BoundedEntries.tensorApply a0 ((a2.mul (a3 k.1)).mul a1)) k.2.1 k.2.2
  choose hVolumeBound h2 using fun k : TensorIndex2 g => (BoundedEntries.tensorApply a0 ((a2.mul (a3 k.1)).mul a1)).mul a2 k.2.1 k.2.2
  refine ⟨fun l => ![hRPos6 l.2, liftElem l.2, hVolumeBound l.2] l.1, fun d ζ => ?_⟩
  rw [corner_invariant_iff_offDiagonal_zero _ _ (blockProjector_mul_blockProjector _ _)]
  constructor
  · intro h
    refine matrix_induction _ (fun Y Y' a b => ?_) (fun a Y b => ?_) (by simp) fun q => ⟨?_, ?_, ?_⟩
    · have e : Y + Y' - periodMatrix3 (tau2 w ζ) * (Y + Y') * (1 - periodMatrix3 (tau2 w ζ)) =
          (Y - periodMatrix3 (tau2 w ζ) * Y * (1 - periodMatrix3 (tau2 w ζ))) +
            (Y' - periodMatrix3 (tau2 w ζ) * Y' * (1 - periodMatrix3 (tau2 w ζ))) := by noncomm_ring
      rw [e]
      simp only [map_add, mul_add, add_mul, a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2, add_zero, and_self]
    · simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul, b.1, b.2.1, b.2.2, smul_zero,
        and_self]
    · ext i j
      exact (congrFun (h0 (q, (i, j))) (d, ζ)).symm.trans (h (0, (q, (i, j))))
    · ext i j
      exact (congrFun (h1 (q, (i, j))) (d, ζ)).symm.trans (h (1, (q, (i, j))))
    · ext i j
      exact (congrFun (h2 (q, (i, j))) (d, ζ)).symm.trans (h (2, (q, (i, j))))
  · rintro h ⟨l, k⟩
    have := h (single k.1.1 k.1.2 1)
    fin_cases l
    · exact (congrFun (h0 k) (d, ζ)).trans (congrFun (congrFun this.1 _) _)
    · exact (congrFun (h1 k) (d, ζ)).trans (congrFun (congrFun this.2.1 _) _)
    · exact (congrFun (h2 k) (d, ζ)).trans (congrFun (congrFun this.2.2 _) _)

end Siegel2.Count2.flagWeightsSatisfy
