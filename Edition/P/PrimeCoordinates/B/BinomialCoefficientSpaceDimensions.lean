/- Reading edition
Defines coefficient spaces using binomial transforms and proves a recursive dimension
bound by summing coordinates and applying a tail-sum transformation to the kernel.
-/

module
public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
public import P.Analytic.P.PairedImportBundleE

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationSteps
open LocalModels FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def toSubmodule2 (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ : Unit => LinearMap.id)
theorem mem_iff_apply_mem_to_submodule {A : M.Sub Unit} {x : Unit → M.W} : x ∈ A.1 ↔ x () ∈ toSubmodule2 A := Iff.rfl
theorem toSubmodule_mono {A B : M.Sub Unit} (h : A ≤ B) : toSubmodule2 A ≤ toSubmodule2 B := fun _ hx => h hx

def co {e : ℕ} (j : ℕ) (f : Fin e → M.W) : M.W := ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) • f i
def binomialMatrix (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin e) K := fun j i => ((i : ℕ).choose j : ℕ)
def ev (K : Type) [Field K] (e : ℕ) : Matrix Unit (Fin e) K := fun _ _ => 1
def coordWeight (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) K := fun i k => if (i : ℕ) < k then 1 else 0

theorem co_eq_zero_of_le {e j : ℕ} (h : e ≤ j) (f : Fin e → M.W) : co j f = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Nat.choose_eq_zero_of_lt (i.2.trans_le h), Nat.cast_zero, zero_smul]

theorem ev_action_eq_sum {e : ℕ} (f : Fin e → M.W) : act2 M.W (ev K e) f () = ∑ i, f i := by
  simp [arithmeticAction_apply, ev]

theorem co_zero_eq_sum {e : ℕ} (f : Fin e → M.W) : co 0 f = ∑ i, f i := by simp [co]

theorem coordWeight_action_eq_tail_sum {e : ℕ} (f : Fin (e + 1) → M.W) (i : Fin e) :
    act2 M.W (coordWeight K e) f i = ∑ k : Fin (e + 1), if (i : ℕ) < k then f k else 0 := by
  simp only [arithmeticAction_apply, coordWeight]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

private theorem sum_choose_lt_eq_choose_succ {e k : ℕ} (hk : k ≤ e) (j : ℕ) :
    ∑ i : Fin e, (if (i : ℕ) < k then (i : ℕ).choose j else 0) = k.choose (j + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then i.choose j else 0)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h2 : ∑ x ∈ Finset.range m, (if k + x < k then (k + x).choose j else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [Finset.sum_range_add, h2, add_zero, Finset.sum_congr rfl fun i hi =>
    (by simp [Finset.mem_range.1 hi] : (if i < k then i.choose j else 0) = i.choose j)]
  clear hk h2
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', add_comm]

theorem co_coordWeight_eq_succ {e : ℕ} (j : ℕ) (f : Fin (e + 1) → M.W) : co j (act2 M.W (coordWeight K e) f) = co (j + 1) f := by
  simp only [co, coordWeight_action_eq_tail_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sum_choose_lt_eq_choose_succ (Nat.lt_succ_iff.1 k.2) j, Nat.cast_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem eq_zero_of_sum_and_coordWeight_eq_zero {e : ℕ} {f : Fin (e + 1) → M.W} (h₀ : ∑ i, f i = 0) (h : act2 M.W (coordWeight K e) f = 0) : f = 0 := by
  have S : ∀ n : ℕ, ∑ k : Fin (e + 1), (if n ≤ (k : ℕ) then f k else 0) = 0 := by
    rintro (_ | m)
    · simpa using h₀
    · by_cases hm : m < e
      · have := congrFun h ⟨m, hm⟩
        rw [coordWeight_action_eq_tail_sum] at this
        simpa only [Nat.add_one_le_iff, Pi.zero_apply] using this
      · exact Finset.sum_eq_zero fun k _ => by simp; omega
  funext i
  have := (S i).trans (S (i + 1)).symm
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single i] at this
  · simpa using this
  · intro k _ hk
    have : (k : ℕ) ≠ i := fun e => hk (Fin.ext e)
    split_ifs <;> first | omega | simp
  · simp

variable (A A' : ℕ → M.Sub Unit) (P : ℤ → M.Sub Unit)

def coefficientSpace (e : ℕ) (l : ℤ) : M.Sub (Fin e) :=
  productSub (fun i : Fin e => A i ⊓ A' (e - 1 - i)) ⊓ (productSub fun j : Fin e => P (l - j)).comap2 (binomialMatrix K e)
def Val (e : ℕ) (l : ℤ) : M.Sub Unit := (coefficientSpace A A' P e l).map (ev K e)

variable {A A' P}
theorem mem_coefficientSpace_iff {e : ℕ} {l : ℤ} {f : Fin e → M.W} : f ∈ (coefficientSpace A A' P e l).1 ↔
    (∀ i : Fin e, f i ∈ toSubmodule2 (A i) ∧ f i ∈ toSubmodule2 (A' (e - 1 - i))) ∧ ∀ j : ℕ, co j f ∈ toSubmodule2 (P (l - j)) := by
  change f ∈ (productSub _).1 ∧ act2 M.W (binomialMatrix K e) f ∈ (productSub _).1 ↔ _
  rw [mem_sigmaTensor_iff, mem_sigmaTensor_iff]
  refine and_congr Iff.rfl ⟨fun h j => ?_, fun h j => h j⟩
  by_cases hj : j < e
  · exact h ⟨j, hj⟩
  · rw [co_eq_zero_of_le (not_lt.1 hj)]
    exact zero_mem _

theorem mem_val_iff {e : ℕ} {l : ℤ} {y : M.W} : y ∈ toSubmodule2 (Val A A' P e l) ↔ ∃ f ∈ (coefficientSpace A A' P e l).1, ∑ i, f i = y := by
  constructor
  · rintro ⟨f, hf, h⟩; exact ⟨f, hf, (ev_action_eq_sum f).symm.trans (congrFun h ())⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, funext fun _ => ev_action_eq_sum f⟩

theorem val_le_step (e : ℕ) (l : ℤ) : Val A A' P e l ≤ P l := by
  rintro _ ⟨f, hf, rfl⟩
  have := (mem_coefficientSpace_iff.1 hf).2 0
  rw [co_zero_eq_sum, Nat.cast_zero, sub_zero] at this
  rw [mem_iff_apply_mem_to_submodule, ev_action_eq_sum]
  exact this

theorem coefficientSpace_eq_bot_of_inf_eq_bot {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (l : ℤ) : coefficientSpace A A' P e l = ⊥ := by
  refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot K).2 (funext fun i => ?_)
  have : (fun _ : Unit => f i) ∈ (A i ⊓ A' (e - 1 - i)).1 := (mem_coefficientSpace_iff.1 hf).1 i
  rw [h i i.2] at this
  exact congrFun ((Submodule.mem_bot K).1 this) ()

variable (hA : Monotone A) (hA' : Monotone A')
include hA hA'

theorem coordWeight_mem_of_sum_eq_zero {e : ℕ} {l : ℤ} {f : Fin (e + 1) → M.W} (hf : f ∈ (coefficientSpace A A' P (e + 1) l).1) (h₀ : ∑ i, f i = 0) :
    act2 M.W (coordWeight K e) f ∈ (coefficientSpace A A' P e (l - 1)).1 := by
  have hf' := mem_coefficientSpace_iff.1 hf
  refine mem_coefficientSpace_iff.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  ·
    have hs : act2 M.W (coordWeight K e) f i = -∑ k : Fin (e + 1), if (k : ℕ) ≤ i then f k else 0 := by
      rw [coordWeight_action_eq_tail_sum, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun k _ => by split_ifs <;> first | omega | simp).trans h₀
    rw [hs]
    refine neg_mem (Submodule.sum_mem _ fun k _ => ?_)
    split_ifs with hk
    · exact toSubmodule_mono (hA hk) (hf'.1 k).1
    · exact zero_mem _
  · rw [coordWeight_action_eq_tail_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    split_ifs with hk
    · exact toSubmodule_mono (hA' (by omega)) (hf'.1 k).2
    · exact zero_mem _
  · rw [co_coordWeight_eq_succ, show l - 1 - (j : ℤ) = l - ((j + 1 : ℕ) : ℤ) by push_cast; ring]
    exact hf'.2 (j + 1)

theorem dim_coefficientSpace_succ_le (e : ℕ) (l : ℤ) :
    size2 (coefficientSpace A A' P (e + 1) l) ≤ size2 (Val A A' P (e + 1) l) + size2 (coefficientSpace A A' P e (l - 1)) := by
  set S := coefficientSpace A A' P (e + 1) l
  set Z := S ⊓ SubmoduleModel.Sub.comap2 (ev K (e + 1)) ⊥
  have h0 : ∀ f ∈ Z.1, ∑ i, f i = 0 := fun f hf => (ev_action_eq_sum f).symm.trans (congrFun ((Submodule.mem_bot K).1 hf.2) ())
  have hInfEqBot : Z ⊓ SubmoduleModel.Sub.comap2 (coordWeight K e) ⊥ = ⊥ :=
    eq_bot_iff.2 fun f hf => (Submodule.mem_bot K).2 (eq_zero_of_sum_and_coordWeight_eq_zero (h0 f hf.1) ((Submodule.mem_bot K).1 hf.2))
  rw [dim_eq_map_add_ker (ev K (e + 1)) S, dim_eq_map_add_ker (coordWeight K e) Z, hInfEqBot, dim_bot, add_zero]
  refine add_le_add le_rfl (dim_mono ?_)
  rintro _ ⟨f, hf, rfl⟩
  exact coordWeight_mem_of_sum_eq_zero hA hA' hf.1 (h0 f hf)

theorem dim_coefficientSpace_le_sum_val {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (t : ℕ) (l : ℤ) :
    size2 (coefficientSpace A A' P (e + t) l) ≤ ∑ s ∈ Finset.range t, size2 (Val A A' P (e + (t - s)) (l - s)) := by
  induction t generalizing l with
  | zero => rw [Finset.sum_range_zero, add_zero, coefficientSpace_eq_bot_of_inf_eq_bot h, dim_bot]
  | succ t ih =>
    have key : size2 (coefficientSpace A A' P (e + (t + 1)) l) ≤ size2 (Val A A' P (e + (t + 1)) l) + size2 (coefficientSpace A A' P (e + t) (l - 1)) :=
      dim_coefficientSpace_succ_le hA hA' (e + t) l
    rw [Finset.sum_range_succ']
    have hs : ∀ s ∈ Finset.range t, size2 (Val A A' P (e + (t + 1 - (s + 1))) (l - ((s + 1 : ℕ) : ℤ))) =
        size2 (Val A A' P (e + (t - s)) (l - 1 - s)) := fun s _ => by
      rw [show t + 1 - (s + 1) = t - s by omega, show l - ((s + 1 : ℕ) : ℤ) = l - 1 - s by push_cast; ring]
    rw [Finset.sum_congr rfl hs, Nat.sub_zero, Nat.cast_zero, sub_zero]
    linarith [ih (l - 1)]

end AuxiliaryTheory.PrimeCoordinates.FiltrationSteps
