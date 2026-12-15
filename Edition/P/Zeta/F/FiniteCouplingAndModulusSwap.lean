/- Reading edition
Constructs a finite bijection bounding fiber mismatches by fiber size differences, bounds
modular reduction fiber counts from both sides, and builds a product bijection
approximately preserving first-coordinate reductions across different moduli.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZetaTheory.ZeroDensityData2.ModulusCoupling2

theorem exists_equiv_mismatch_le_fiber_diff {α β C : Type} [Fintype α] [Fintype β] [Fintype C] [DecidableEq C]
    (fa : α → C) (fb : β → C) (h : Fintype.card α = Fintype.card β) :
    ∃ e : α ≃ β, (Finset.univ.filter fun a => fb (e a) ≠ fa a).card ≤
      ∑ c, ((Finset.univ.filter fun a => fa a = c).card - (Finset.univ.filter fun b => fb b = c).card) := by
  classical
  set m : C → ℕ := fun c =>
    min (Finset.univ.filter fun a => fa a = c).card (Finset.univ.filter fun b => fb b = c).card
  have hA : ∀ c, ∃ t ⊆ Finset.univ.filter (fun a => fa a = c), t.card = m c :=
    fun c => Finset.exists_subset_card_eq (min_le_left _ _)
  have hB : ∀ c, ∃ t ⊆ Finset.univ.filter (fun b => fb b = c), t.card = m c :=
    fun c => Finset.exists_subset_card_eq (min_le_right _ _)
  choose tA htA hFirstSpec7 using hA
  choose blockSet hMemFilter5 hMultiplicityB using hB
  let pA : α → Prop := fun a => a ∈ tA (fa a)
  let pB : β → Prop := fun b => b ∈ blockSet (fb b)
  have hFiberCardA : ∀ c, Fintype.card {x : {a // pA a} // fa x.1 = c} = m c := by
    intro c
    rw [← hFirstSpec7 c, Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter pA (fun a => fa a = c)),
      Fintype.card_subtype]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pA]
    constructor
    · rintro ⟨h1, rfl⟩; exact h1
    · intro h2
      have h3 := (Finset.mem_filter.1 (htA c h2)).2
      exact ⟨h3 ▸ h2, h3⟩
  have hFiberCardB : ∀ c, Fintype.card {x : {b // pB b} // fb x.1 = c} = m c := by
    intro c
    rw [← hMultiplicityB c, Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter pB (fun b => fb b = c)),
      Fintype.card_subtype]
    congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pB]
    constructor
    · rintro ⟨h1, rfl⟩; exact h1
    · intro h2
      have h3 := (Finset.mem_filter.1 (hMemFilter5 c h2)).2
      exact ⟨h3 ▸ h2, h3⟩
  let fiberEquiv : {a // pA a} ≃ {b // pB b} :=
    Equiv.ofFiberEquiv (f := fun x : {a // pA a} => fa x.1) (g := fun y : {b // pB b} => fb y.1)
      (fun c => Fintype.equivOfCardEq (by rw [hFiberCardA, hFiberCardB]))
  have hFiberEquivComm : ∀ x, fb (fiberEquiv x).1 = fa x.1 := fun x =>
    Equiv.ofFiberEquiv_map (f := fun x : {a // pA a} => fa x.1) (g := fun y : {b // pB b} => fb y.1) _ x
  have hCardA : Fintype.card {a // pA a} = ∑ c, m c := by
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv (fun x : {a // pA a} => fa x.1)).symm, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun c _ => hFiberCardA c
  have hCardB : Fintype.card {b // pB b} = ∑ c, m c := by
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv (fun y : {b // pB b} => fb y.1)).symm, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun c _ => hFiberCardB c
  have cardα : Fintype.card α = ∑ c, (Finset.univ.filter fun a => fa a = c).card := by
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv fa).symm, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun c _ => Fintype.card_subtype _
  have hComplCardEq : Fintype.card {a // ¬ pA a} = Fintype.card {b // ¬ pB b} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hCardA, hCardB, h]
  let e : α ≃ β := (Equiv.sumCompl pA).symm.trans
    ((Equiv.sumCongr fiberEquiv (Fintype.equivOfCardEq hComplCardEq)).trans (Equiv.sumCompl pB))
  refine ⟨e, ?_⟩
  have hsub : (Finset.univ.filter fun a => fb (e a) ≠ fa a) ⊆ Finset.univ.filter fun a => ¬ pA a := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    intro hpa
    apply ha
    have : e a = (fiberEquiv ⟨a, hpa⟩ : β) := by
      simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hpa, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.sumCompl_apply_inl]
    rw [this]
    exact hFiberEquivComm ⟨a, hpa⟩
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  rw [← Fintype.card_subtype, Fintype.card_subtype_compl, hCardA, cardα]
  rw [← Finset.sum_tsub_distrib _ (fun c _ => min_le_left _ _)]
  exact Finset.sum_congr rfl fun c _ => by omega

theorem modulus_mul_card_residue_fiber_le (q M : ℕ) [NeZero q] [NeZero M] (c : ZMod M) :
    M * (Finset.univ.filter fun x : ZMod q => (((x.val : ℤ) : ZMod M)) = c).card ≤ q + M := by
  classical
  have hsub : ((Finset.univ.filter fun x : ZMod q => (((x.val : ℤ) : ZMod M)) = c).image
      fun x => x.val / M) ⊆ Finset.range (q / M + 1) := by
    intro k hk
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hk
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt x).le)
  have hinj : Set.InjOn (fun x : ZMod q => x.val / M)
      (Finset.univ.filter fun x : ZMod q => (((x.val : ℤ) : ZMod M)) = c) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    have hValModEq : x.val % M = y.val % M := by
      have h1 := congrArg ZMod.val hx
      have h2 := congrArg ZMod.val hy
      simp only [Int.cast_natCast, ZMod.val_natCast] at h1 h2
      omega
    apply ZMod.val_injective
    simp only at hxy
    rw [← Nat.div_add_mod x.val M, ← Nat.div_add_mod y.val M, hxy, hValModEq]
  have hcard := (Finset.card_image_of_injOn hinj).symm ▸ Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  calc M * _ ≤ M * (q / M + 1) := Nat.mul_le_mul_left _ hcard
    _ = M * (q / M) + M := by ring
    _ ≤ q + M := by have := Nat.mul_div_le q M; omega

theorem le_mul_card_zmod_fiber_add (q M : ℕ) [NeZero q] [NeZero M] (c : ZMod M) :
    q ≤ M * (Finset.univ.filter fun x : ZMod q => (((x.val : ℤ) : ZMod M)) = c).card + M := by
  classical
  have hc := ZMod.val_lt c
  have hLiftLtQ : ∀ k ∈ Finset.range (q / M), c.val + M * k < q := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h1 : M * (k + 1) ≤ M * (q / M) := Nat.mul_le_mul_left _ hk
    have h2 := Nat.mul_div_le q M
    nlinarith
  have hsub : (Finset.range (q / M)).image (fun k => (((c.val + M * k : ℕ)) : ZMod q)) ⊆
      Finset.univ.filter fun x : ZMod q => (((x.val : ℤ) : ZMod M)) = c := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hLiftLtQ k hk), Int.cast_natCast]
    push_cast
    simp
  have hinj : Set.InjOn (fun k => (((c.val + M * k : ℕ)) : ZMod q)) (Finset.range (q / M)) := by
    intro a ha b hb hab
    have h := congrArg ZMod.val hab
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (hLiftLtQ a ha), Nat.mod_eq_of_lt (hLiftLtQ b hb)] at h
    have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    exact Nat.eq_of_mul_eq_mul_left hM (by omega)
  have hcard := (Finset.card_image_of_injOn hinj) ▸ Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have h3 := Nat.lt_mul_div_succ q (Nat.pos_of_ne_zero (NeZero.ne M))
  nlinarith

theorem exists_witness2 (q q' M : ℕ) [NeZero q] [NeZero q'] [NeZero M] :
    ∃ φ : ZMod q × ZMod q' ≃ ZMod q' × ZMod q,
      (Finset.univ.filter fun p : ZMod q × ZMod q' =>
        (((φ p).1.val : ℤ) : ZMod M) ≠ ((p.1.val : ℤ) : ZMod M)).card ≤ M * (q + q') := by
  classical
  obtain ⟨φ, hφ⟩ := exists_equiv_mismatch_le_fiber_diff (fun p : ZMod q × ZMod q' => ((p.1.val : ℤ) : ZMod M))
    (fun p : ZMod q' × ZMod q => ((p.1.val : ℤ) : ZMod M))
    (by simp only [Fintype.card_prod, ZMod.card]; ring)
  refine ⟨φ, hφ.trans ?_⟩
  have hModulusAux : ∀ (a b : ℕ) [NeZero a] [NeZero b] (c : ZMod M),
      (Finset.univ.filter fun p : ZMod a × ZMod b => ((p.1.val : ℤ) : ZMod M) = c).card =
        (Finset.univ.filter fun x : ZMod a => ((x.val : ℤ) : ZMod M) = c).card * b := by
    intro a b _ _ c
    have : (Finset.univ.filter fun p : ZMod a × ZMod b => ((p.1.val : ℤ) : ZMod M) = c) =
        (Finset.univ.filter fun x : ZMod a => ((x.val : ℤ) : ZMod M) = c) ×ˢ Finset.univ := by
      ext p; simp
    rw [this, Finset.card_product, Finset.card_univ, ZMod.card]
  calc ∑ c : ZMod M, ((Finset.univ.filter fun p : ZMod q × ZMod q' => ((p.1.val : ℤ) : ZMod M) = c).card -
        (Finset.univ.filter fun p : ZMod q' × ZMod q => ((p.1.val : ℤ) : ZMod M) = c).card)
      ≤ ∑ _c : ZMod M, (q + q') := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [hModulusAux, hModulusAux]
        have h1 := modulus_mul_card_residue_fiber_le q M c
        have h2 := le_mul_card_zmod_fiber_add q' M c
        set n := (Finset.univ.filter fun x : ZMod q => ((x.val : ℤ) : ZMod M) = c).card
        set n' := (Finset.univ.filter fun x : ZMod q' => ((x.val : ℤ) : ZMod M) = c).card
        have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
        have key : M * (n * q') ≤ M * (n' * q + (q + q')) := by nlinarith
        have := Nat.le_of_mul_le_mul_left key hM
        omega
    _ = M * (q + q') := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]

end ZetaTheory.ZeroDensityData2.ModulusCoupling2

end
