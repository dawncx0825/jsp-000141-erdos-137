import ScalarFramePriorDigit
import OAI.NumberTheory.Transcendence.Arith.Place.Value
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

def red (v : FinPlace K) (i : Fin v.resPrime.val) :=
  Ideal.Quotient.mk v.asIdeal (i.val : 𝓞 K)

theorem red_inj (v : FinPlace K) : Function.Injective (red v) := by
  have step {i j : Fin v.resPrime.val} (h : red v i = red v j) (hl : j.val ≤ i.val) :
      i = j := by
    have hd : v.resPrime.val ∣ i.val - j.val := by
      rw [← v.natCast_mem,Nat.cast_sub hl]
      exact Ideal.Quotient.eq.mp h
    have h₀ := Nat.eq_zero_of_dvd_of_lt hd (lt_of_le_of_lt (Nat.sub_le ..) i.isLt)
    exact Fin.ext (by omega)
  intro i j h
  rcases le_total j.val i.val with hl|hl
  · exact step h hl
  exact (step h.symm hl).symm

theorem red_onto (hf : v.f = 1) : Function.Surjective (red v) := by
  have hc : Nat.card (𝓞 K ⧸ v.asIdeal) = v.resPrime.val := by
    rw [← pow_one v.resPrime.val,← hf,← v.absNorm_eq,Ideal.absNorm_apply]
    rfl
  let _ := (Nat.card_pos_iff.mp (hc.symm ▸ v.resPrime.property.pos :
    0 < Nat.card (𝓞 K ⧸ v.asIdeal))).2
  let _ := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  refine ((Fintype.bijective_iff_injective_and_card _).mpr ⟨red_inj v,?_⟩).2
  rw [Fintype.card_fin,← Nat.card_eq_fintype_card,hc]

def representative (hf : v.f = 1) (x : 𝓞 K) : 𝓞 K :=
  ((red_onto hf (Ideal.Quotient.mk v.asIdeal x)).choose.val : 𝓞 K)

theorem representative_eq (hf : v.f = 1) (x : 𝓞 K) :
    Ideal.Quotient.mk v.asIdeal (representative hf x) = Ideal.Quotient.mk v.asIdeal x :=
  (red_onto hf (Ideal.Quotient.mk v.asIdeal x)).choose_spec

theorem representative_close (he : v.e = 1) (hf : v.f = 1) (x : 𝓞 K)
    (hne : x - representative hf x ≠ 0) :
    log v.resPrime.val ≤ -log (v.abv (x - representative hf x : 𝓞 K)) := by
  have hm := Ideal.Quotient.eq.mp (representative_eq hf x).symm
  have hs := v.step_pow_e
  rw [he,pow_one] at hs
  have hu := (v.mem_pow_iff (x - representative hf x) 1).mp (by simpa using hm)
  rw [hs,zpow_neg,Int.natCast_one,zpow_one] at hu
  have hp := log_le_log (v.abv.pos (by exact_mod_cast hne)) hu
  rw [log_inv] at hp
  linarith

end
end Erdos137.Scalar.Frame.Cold.Prior
