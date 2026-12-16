/- Reading edition
Defines HasEntropyCost, proves v ≤ h for HasTransferBound a b v under b + u + c =
a + t + c by n-fold scaling, and shows Grothendieck excess γ ≤ v - h is ≤ 0 at 0.
-/

module

public import P.Auxiliary.W.WeightedMatrixTransferCertificates

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.GeneratedSubmoduleCone
open ArithmeticModel

variable {A : ArithmeticModel}

def HasEntropyCost (u : GeneratedClass A) (h : ℝ) : Prop :=
  ∃ (μ : Type) (_ : Fintype μ) (U : μ → A.M.Sub Unit) (hU : ∀ j, U j ∈ A.basicSubs),
    submoduleClass (LocalModels.productSub U) (generated_productSub fun j => generated_of_mem (hU j)) = u ∧
        ∑ j, Real.binEntropy (FiniteRankModel.relativeDimension (U j)) = h

theorem HasEntropyCost.zero_bound : HasEntropyCost (0 : GeneratedClass A) 0 :=
  ⟨Empty, inferInstance, Empty.elim, fun j => j.elim, empty_class_eq_zero _, by simp⟩

theorem HasEntropyCost.of_basic_submodule {U : A.M.Sub Unit} (hU : U ∈ A.basicSubs) :
    HasEntropyCost (submoduleClass U (generated_of_mem hU)) (Real.binEntropy (FiniteRankModel.relativeDimension U)) :=
  ⟨Unit, inferInstance, fun _ => U, fun _ => hU, class_eq_of_eq (constPow_unit_eq U) _ _, by simp⟩

theorem HasEntropyCost.add {u u' : GeneratedClass A} {h h' : ℝ} (hu : HasEntropyCost u h) (hu' :
    HasEntropyCost u' h') : HasEntropyCost (u + u') (h + h') := by
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  obtain ⟨μ', _, U', hU', rfl, rfl⟩ := hu'
  exact ⟨μ ⊕ μ', inferInstance, Sum.elim U U', Sum.rec hU hU', class_eq_of_eq (productSub_sum_elim U U') _ _,
    Fintype.sum_sum_type _⟩

theorem HasEntropyCost.nsmul {u : GeneratedClass A} {h : ℝ} (hu : HasEntropyCost u h) (n : ℕ) :
    HasEntropyCost (n • u) (n * h) := by
  induction n with
  | zero => simpa using HasEntropyCost.zero_bound
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hu

theorem HasTransferBound.le_entropy_of_balance {a b u t : GeneratedClass A} {v h : ℝ} (hab2 :
    HasTransferBound a b v) (hu : HasEntropyCost u h) (e : b + u = a + t) : v ≤ h := by
  obtain ⟨p, rfl, rfl, hPAux⟩ := hab2
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  induction t using GeneratedClass.inductionOnClass with | _ θ T hT
  obtain ⟨f, hf⟩ := classOf_eq_iff.1 e
  have hb (k i) (h : p.g k i ≠ 0) : Real.log |(p.g k i : ℝ)| ≤ Real.log p.R := by
    refine Real.log_le_log (abs_pos.2 (by exact_mod_cast h)) ?_
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast p.bound k i
  have h := SubmoduleIterationData.iteration_gain_nonpos ⟨p.S, p.word, p.g, p.inj, Real.log p.R, hb, U, hU, T, f, hf⟩
  change p.val - _ ≤ 0 at h
  linarith

theorem nsmul_add_eq_of_add_eq {M : Type*} [AddCommMonoid M] {x y c : M} (e : x + c = y + c) (n : ℕ) :
    n • x + c = n • y + c := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, add_assoc, e, add_left_comm, ih, add_left_comm, add_assoc]

theorem HasTransferBound.le_entropy_of_stabilized_balance {a b u t c : GeneratedClass A} {v h : ℝ} (hab2 :
    HasTransferBound a b v) (hu : HasEntropyCost u h)
    (e : b + u + c = a + t + c) : v ≤ h := by
  obtain ⟨w, hw⟩ := HasTransferBound.refl2 c
  have key (n : ℕ) : n * v + w ≤ n * h := by
    refine ((hab2.nsmul n).add hw).le_entropy_of_balance (t := n • t) (hu.nsmul n) ?_
    have h₁ := nsmul_add_eq_of_add_eq e n
    rw [nsmul_add, nsmul_add] at h₁
    rw [add_right_comm, h₁, add_right_comm]
  by_contra hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (-w / (v - h))
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith [key n]

abbrev GrothendieckGroup (A : ArithmeticModel) : Type 1 := Algebra.GrothendieckAddGroup (GeneratedClass A)
abbrev toGrothendieck : GeneratedClass A →+ GrothendieckGroup A := Algebra.GrothendieckAddGroup.of

theorem of_eq_iff_exists_add_eq {a b : GeneratedClass A} : toGrothendieck a = toGrothendieck b ↔ ∃ c, a + c = b + c := by
  have h := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (GeneratedClass A))).eq_iff_exists (x := a) (y := b)
  refine h.trans ⟨fun ⟨c, e⟩ => ⟨c, ?_⟩, fun ⟨c, e⟩ => ⟨⟨c, trivial⟩, ?_⟩⟩
  · rwa [add_comm a, add_comm b]
  · rwa [add_comm a, add_comm b] at e

def HasExcessLowerBound (x : GrothendieckGroup A) (γ : ℝ) : Prop :=
  ∃ a b u t v h, HasTransferBound a b v ∧ HasEntropyCost u h ∧ x = toGrothendieck b + toGrothendieck u - (toGrothendieck a + toGrothendieck t) ∧ γ ≤ v - h

theorem HasExcessLowerBound.zero_bound : HasExcessLowerBound (0 : GrothendieckGroup A) 0 := ⟨0, 0, 0, 0, 0, 0, .zero_bound, .zero_bound, by simp, by simp⟩

theorem HasExcessLowerBound.add {x y : GrothendieckGroup A} {γ δ : ℝ} (hx : HasExcessLowerBound x γ) (hy : HasExcessLowerBound y δ) :
    HasExcessLowerBound (x + y) (γ + δ) := by
  obtain ⟨a, b, u, t, v, h, h₁, h₂, rfl, h₃⟩ := hx
  obtain ⟨a', b', u', t', v', h', h₁', h₂', rfl, h₃'⟩ := hy
  refine ⟨_, _, _, t + t', _, _, h₁.add h₁', h₂.add h₂', ?_, by linarith⟩
  simp only [map_add]
  abel

theorem HasExcessLowerBound.nsmul {x : GrothendieckGroup A} {γ : ℝ} (hx : HasExcessLowerBound x γ) (n : ℕ) : HasExcessLowerBound (n • x) (n * γ) := by
  induction n with
  | zero => simpa using HasExcessLowerBound.zero_bound
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hx

theorem HasExcessLowerBound.of_transfer_bound {a b : GeneratedClass A} {v : ℝ} (h : HasTransferBound a b v) :
    HasExcessLowerBound (toGrothendieck b - toGrothendieck a) v :=
  ⟨a, b, 0, 0, v, 0, h, .zero_bound, by simp, by simp⟩

theorem HasExcessLowerBound.of_entropy_cost {u : GeneratedClass A} {h : ℝ} (hu : HasEntropyCost u h) :
    HasExcessLowerBound (toGrothendieck u) (-h) :=
  ⟨0, 0, u, 0, 0, h, .zero_bound, hu, by simp, by simp⟩

theorem HasExcessLowerBound.neg2 (t : GeneratedClass A) : HasExcessLowerBound (-toGrothendieck t) 0 := ⟨0, 0, 0,
    t, 0, 0, .zero_bound, .zero_bound, by simp, by simp⟩

theorem HasExcessLowerBound.nonpos_of_zero {γ : ℝ} (h : HasExcessLowerBound (0 : GrothendieckGroup A) γ) : γ ≤ 0 := by
  obtain ⟨a, b, u, t, v, h, h₁, h₂, e, h₃⟩ := h
  rw [eq_comm, sub_eq_zero, ← map_add, ← map_add, of_eq_iff_exists_add_eq] at e
  obtain ⟨c, e⟩ := e
  linarith [h₁.le_entropy_of_stabilized_balance h₂ e]

end AuxiliaryTheory.GeneratedSubmoduleCone
