/- Reading edition
Proves computability of iteration with a computable iteration count and starting value,
then applies it twice to the growth amplification operator.
-/

module
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates

@[expose] public section

namespace ArithmeticCore.V.Vojta

private theorem computable_variable_iterate {G f g : ℕ → ℕ} (hG : Computable G) (hf : Computable f)
    (hg : Computable g) : Computable fun b => G^[f b] (g b) :=
  (Computable.nat_rec hf hg (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun b => by
    induction f b <;> simp [*, -Function.iterate_succ, Function.iterate_succ']

theorem computable_amplify_growth : GrowthAmplificationComputable := fun _ hG =>
  computable_variable_iterate hG (computable_variable_iterate hG (Computable.const 99) Computable.id) Computable.id

end ArithmeticCore.V.Vojta
