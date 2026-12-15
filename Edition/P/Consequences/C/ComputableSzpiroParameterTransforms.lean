/- Reading edition
Uses computable affine parameter changes and composition to derive four computable binary
functions and one computable unary function from a computable binary input.
-/

module
public import P.Consequences.E.ExplicitAbcCorollaryDependencies


@[expose] public section

namespace ArithmeticResults

private theorem computable_nat_affine (a b : ℕ) : Computable fun n : ℕ => a * n + b :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.id)
    (Primrec.const b)).to_comp

private theorem computable_postcomp_map_second {A : ℕ → ℕ → ℕ} (hA : Computable₂ A) {f g : ℕ → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable₂ fun d m => f (A d (g m)) :=
  hf.comp (hA.comp Computable.fst (hg.comp Computable.snd))

theorem computable_szpiro_transforms : SecondaryConstantsComputable := by
  intro A hA
  have hs : Computable szpiroIndex2 := (computable_nat_affine 36 40).of_eq fun _ => rfl
  have hf : Computable heightIndexShift := (computable_nat_affine 3 7).of_eq fun _ => rfl
  have h1 : Computable₂ (jHeightConstant A) := by
    have := computable_postcomp_map_second hA (computable_nat_affine 7 84) hs
    refine this.of_eq ?_
    intro p
    simp only [jHeightConstant]
    ring
  have h2 : Computable₂ (szpiroFieldSharpConst2 A) :=
    computable_postcomp_map_second hA (computable_nat_affine 7 72) hs
  have h3 : Computable₂ (faltingsFieldConstant A) := by
    have := computable_postcomp_map_second hA (computable_nat_affine 2 24) hf
    refine this.of_eq ?_
    intro p
    simp only [faltingsFieldConstant]
    ring
  have h4 : Computable₂ (faltingsFieldDiscrConstant A) :=
    computable_postcomp_map_second hA (computable_nat_affine 2 15) hf
  refine ⟨h1, h2, h3, h4, ?_⟩
  exact ((computable_nat_affine 7 84).comp (hA.comp Computable.id (Computable.const 40))).of_eq
    fun d => by simp only [id_eq, goodReductionConstant, jHeightConstant, szpiroIndex2]; ring

end ArithmeticResults
