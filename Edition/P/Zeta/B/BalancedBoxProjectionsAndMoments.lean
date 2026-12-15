/- Reading edition
Establishes balance for coordinate and merged lower projections on finite boxes and proves
that prime reduction preserves the first moment.
-/

module

public import P.Zeta.P.PairedResidueBoxTransformations
public import P.ZeroEstimates.R.ReducedSupportFiberComparison

@[expose] public section

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.BalancedBoxProjections

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

theorem balanced_comp_equiv {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ'] {f : Γ → Δ}
    (hf : isBalancedMap f) (g : Δ ≃ Δ') : isBalancedMap (g ∘ f) := by
  intro c
  have h1 : Nat.card {x // (g ∘ f) x = c} = Nat.card {x // f x = g.symm c} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      simp only [Function.comp_apply]
      exact (Equiv.eq_symm_apply g).symm)
  rw [h1, ← Fintype.card_congr g]
  exact hf _

theorem is_balanced_map_of_surjective {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G]
    [Fintype H] (f : G →+ H) (hf : Function.Surjective f) : isBalancedMap f := by
  intro c
  obtain ⟨x₀, hx₀⟩ := hf c
  have h1 : Nat.card {x // f x = c} = Nat.card f.ker := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1 - x₀, by simp [AddMonoidHom.mem_ker, x.2, hx₀]⟩
        invFun := fun y => ⟨y.1 + x₀, by simp [(AddMonoidHom.mem_ker).1 y.2, hx₀]⟩
        left_inv := fun x => by ext; simp
        right_inv := fun y => by ext; simp }
  have h2 : f.ker.index = Fintype.card H := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective f hf, AddSubgroup.card_top,
      Nat.card_eq_fintype_card]
  rw [h1, ← h2, AddSubgroup.card_mul_index, Nat.card_eq_fintype_card]

def proj {σ : Type} {Q : σ → ℕ} (α : σ) (X : Box Q) : ZMod (Q α) := X α

theorem proj_balanced {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] (α : σ) :
    isBalancedMap (proj (Q := Q) α) := by
  show isBalancedMap (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) α : Box Q → ZMod (Q α))
  refine is_balanced_map_of_surjective _ fun c => ⟨Pi.single α c, by simp⟩

def lowerResidueProj {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : PairDecomposition Pl Rest σ) {Q : σ → ℕ} (a : ℕ) (π : Pl) (X' : Box (e.scaledModuli a Q)) :
    ZMod (Q (e.lo π)) :=
  ((e.recoveredLowerValue a X' π : ℕ) : ZMod (Q (e.lo π)))

theorem lower_residue_proj_balanced {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : PairDecomposition Pl Rest σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.scaledModuli a Q α)] (ha : e.AdmissibleScale a Q) (π : Pl) : isBalancedMap (lowerResidueProj e (Q := Q) a π) := by
  classical
  have : NeZero a := ⟨by have := ha.1; omega⟩
  have hlo : e.scaledModuli a Q (e.lo π) = Q (e.lo π) / a := by simp [PairDecomposition.scaledModuli, PairDecomposition.lo]
  have hAuxWidthUp : e.scaledModuli a Q (e.up π) = a * Q (e.up π) := by simp [PairDecomposition.scaledModuli, PairDecomposition.up]
  have hLoNeUp : e.lo π ≠ e.up π := by simp [PairDecomposition.up, PairDecomposition.lo]
  have hdvd : a ∣ e.scaledModuli a Q (e.up π) := hAuxWidthUp ▸ dvd_mul_right a _
  let h : Box (e.scaledModuli a Q) →+ ZMod (e.scaledModuli a Q (e.lo π)) × ZMod a :=
    (Pi.evalAddMonoidHom (fun β => ZMod (e.scaledModuli a Q β)) (e.lo π)).prod
      ((ZMod.castHom hdvd (ZMod a)).toAddMonoidHom.comp
        (Pi.evalAddMonoidHom (fun β => ZMod (e.scaledModuli a Q β)) (e.up π)))
  have hs : Function.Surjective h := by
    rintro ⟨x, r⟩
    refine ⟨Pi.single (e.lo π) x + Pi.single (e.up π) ((r.val : ℕ) : ZMod (e.scaledModuli a Q (e.up π))), ?_⟩
    simp [h, hLoNeUp, hLoNeUp.symm]
  let combineResidues : ZMod (e.scaledModuli a Q (e.lo π)) × ZMod a → ZMod (Q (e.lo π)) :=
    fun p => ((a * p.1.val + p.2.val : ℕ) : ZMod (Q (e.lo π)))
  have hQ : Q (e.lo π) / a * a = Q (e.lo π) := Nat.div_mul_cancel (ha.2 π)
  have hinj : Function.Injective combineResidues := by
    rintro ⟨x, r⟩ ⟨x', r'⟩ hxy
    have hx : x.val < Q (e.lo π) / a := hlo ▸ ZMod.val_lt x
    have hx' : x'.val < Q (e.lo π) / a := hlo ▸ ZMod.val_lt x'
    have hr : r.val < a := ZMod.val_lt r
    have hr' : r'.val < a := ZMod.val_lt r'
    have hb : ∀ (u v : ℕ), u < Q (e.lo π) / a → v < a → a * u + v < Q (e.lo π) := by
      intro u v hu hvLtA
      calc a * u + v < a * (u + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ a * (Q (e.lo π) / a) := Nat.mul_le_mul_left _ hu
        _ = Q (e.lo π) := by rw [Nat.mul_comm]; exact hQ
    have h1 := congrArg ZMod.val hxy
    simp only [combineResidues, ZMod.val_natCast, Nat.mod_eq_of_lt (hb _ _ hx hr),
      Nat.mod_eq_of_lt (hb _ _ hx' hr')] at h1
    have e2 : r.val = r'.val := by
      have := congrArg (· % a) h1
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] using this
    have e1 : x.val = x'.val := by
      have ha0 : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
      have := congrArg (· / a) h1
      simpa [Nat.mul_add_div ha0, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr'] using this
    exact Prod.ext (ZMod.val_injective _ e1) (ZMod.val_injective _ e2)
  have hcard : Fintype.card (ZMod (e.scaledModuli a Q (e.lo π)) × ZMod a) = Fintype.card (ZMod (Q (e.lo π))) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, hlo, hQ]
  have hbij : Function.Bijective combineResidues := (Fintype.bijective_iff_injective_and_card combineResidues).2 ⟨hinj, hcard⟩
  have hEquivCompEq : lowerResidueProj e (Q := Q) a π = Equiv.ofBijective combineResidues hbij ∘ h := by
    funext X
    simp only [lowerResidueProj, PairDecomposition.recoveredLowerValue, Function.comp_apply, Equiv.ofBijective_apply, combineResidues, h,
      AddMonoidHom.prod_apply, AddMonoidHom.coe_comp, Pi.evalAddMonoidHom_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [hEquivCompEq]
  exact balanced_comp_equiv (is_balanced_map_of_surjective h hs) _

theorem first_moment_reduce_filtration {w : ZeroEstimates.Setup2} (P : Nat.Primes) (y : w.A.M.F) : (w.A.restrictValue P y).mean2 = y.mean2 := by
  rw [Filtration2.degree_eq_integral_fst (w.A.restrictValue P y) (w.A.restrictValue P y), Filtration2.degree_eq_integral_fst y y]
  unfold ArithmeticModel.restrictValue
  rw [Filtration2.joint_measure_map_of_inner_le]
  rw [inner_self, inner_self, (Filtration2.inner_le_map_and_norm_map _ _ _ y y).2]

end ZetaTheory.WeightedStepFiberCompatibility.BalancedBoxProjections
