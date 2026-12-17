import ScalarFramePriorOrbit
import ScalarFramePriorAdvance
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

open Real Profile
variable {W : World L.series} {z : W.Val (fun _ => X)} {J : Sector}
  {x a : X → 𝓞 K} {D : Band} {t : ℝ}

variable {I : Type} [Fintype I]
namespace Step
variable (s : Step v I)

instance finiteDigit : Finite s.Digit := by
  let _ : NeZero v.resPrime.val := ⟨v.resPrime.property.ne_zero⟩
  let r : ModO K v.resPrime.val → s.Digit := fun m =>
    Ideal.Quotient.mk s.ideal (ModO.rep (RingOfIntegers.basis K) m)
  exact Finite.of_surjective r fun d =>
    ⟨modO v.resPrime.val (Ideal.Quotient.mk_surjective d).choose,s.lifted d⟩

theorem factor_ne : s.factor ≠ 0 :=
  fun h => (show (v.resPrime.val : 𝓞 K) ≠ 0 by exact_mod_cast v.resPrime.property.ne_zero)
    (zero_dvd_iff.mp (h ▸ s.factor_dvd))

theorem put_inj : Function.Injective fun z : 𝓞 K × s.Digit => s.put z.1 z.2 := by
  rintro ⟨x,d⟩ ⟨y,e⟩ h
  change s.put x d = s.put y e at h
  have hd : d = e := by simpa only [s.put_mod] using congrArg (Ideal.Quotient.mk s.ideal) h
  subst e
  exact Prod.ext (mul_left_cancel₀ s.factor_ne (add_right_cancel h)) rfl

theorem factor_conj_dvd (σ : Gal(K/ℚ)) : σ • s.factor ∣ (v.resPrime.val : 𝓞 K) := by
  have h := map_dvd (MulSemiringAction.toRingHom _ _ σ) s.factor_dvd
  rw [map_natCast] at h
  exact h
end Step

variable {ι : Type} [Fintype ι] {ix : ι → Type} [∀ j, Fintype (ix j)]
namespace Alphabet
variable (s : ∀ j, Step v (ix j)) (S : ι → Sector)
abbrev Letters := ∀ j, (s j).Digit
def alphabet : Env (Letters s) := Env.pi fun j => Env.atom (S j) (s j).Digit

def bank : Bank K (alphabet s S) where
  I := ι
  sector := S
  f := fun d j => (s j).lift (d j)
  typed := fun j _ _ h => congrArg (s j).lift (h j le_rfl)
  sep := by
    intro d e h
    funext j
    have hh : (s j).lift (d j) = (s j).lift (e j) := congrFun h j
    simpa only [(s j).lifted] using congrArg (Ideal.Quotient.mk (s j).ideal) hh

theorem bank_price [Profiles] (B : WindowPrice.System K) (hf : v.f = 1) (ht : 0 ≤ t) :
    B.C.cost ((bank s S).take t) =
      ∑ j, (S j).mass*t*(Fintype.card (ix j) * log v.resPrime.val) := by
  refine (Bank.price (U:=fun j => (s j).Digit) (sector:=S) B (bank s S) ht).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(s j).digit_card hf,Nat.cast_pow,Real.log_pow]

end Alphabet

end
end Erdos137.Scalar.Frame.Cold.Prior
