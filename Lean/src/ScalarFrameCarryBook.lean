import ScalarFrameCarryPool
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K : Type} [Field K] [NumberField K] {δ : 𝓞 K} {I : Type} [Fintype I]
  {n : ℕ}

namespace Pool
variable {T : Finset (FinPlace K)} {v : FinPlace K} {d a b : ℕ} {C ε : ℝ}

abbrev depths (T : Finset (FinPlace K)) (n d a b : ℕ) :=
  Context.layers n (orders T a b) (marked T) d
abbrev widths (v : FinPlace K) (T : Finset (FinPlace K)) (n d a b : ℕ) :=
  Context.width n (modulus v T a b) v.resPrime.val d
theorem modulus_pos (v : FinPlace K) (T : Finset (FinPlace K)) (a b : ℕ) :
    0 < modulus v T a b := Nat.mul_pos (pow_pos v.resPrime.property.pos _) (pow_pos (support_pos T) _)
theorem width_pos (i : Fin n) : 0 < widths v T n d a b i := by
  apply Nat.mul_pos (modulus_pos ..)
  split
  · exact v.resPrime.property.pos
  · norm_num
theorem reserve {w : ℕ} (hw : w ≤ b) (i : Fin n) :
    support T ^ w ∣ widths v T n d a b i :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ hw) _) _

theorem fresh (hT : Closed T) {z : FinPlace K} (hz : z ∉ T)
    (hne : z.resPrime.val ≠ v.resPrime.val) (i : Fin n) :
    ¬ z.resPrime.val ∣ widths v T n d a b i := by
  have hp := z.resPrime.property
  have h : ¬ z.resPrime.val ∣ v.resPrime.val := mt
    (Nat.prime_dvd_prime_iff_eq hp v.resPrime.property).mp hne
  have hj := mt (hT.dvd_iff z).mp hz
  unfold widths Context.width modulus
  intro hdiv
  rcases hp.dvd_mul.mp hdiv with h₀ | h₀
  · rcases hp.dvd_mul.mp h₀ with h₁ | h₁
    · exact h (hp.dvd_of_dvd_pow h₁)
    · exact hj (hp.dvd_of_dvd_pow h₁)
  · split at h₀
    · exact h h₀
    · exact hp.not_dvd_one h₀

variable [IsGalois ℚ K] {c : Context K (Places T)}

theorem book (hT : Closed T) (he : v.e = 1) (hf : v.f = 1)
    (hc : c.v = label v T) (hn : 0 < n) (hd : d ≤ n)
    (box : Shear.Box K n d v.resPrime.val hd C ε) (a b : ℕ) :
    Function.Bijective (fun z : (Fin n → ModO K (modulus v T a b)) ×
        (Fin d → ModO K v.resPrime.val) =>
      c.reduce hn (depths T n d a b) (Shear.lin hd box.U (Shear.merge box.s z))) ∧
      c.logSize (depths T n d a b) = Module.finrank ℚ K *
        (n * (log (modulus v T a b) + Shear.unitWidth n d v.resPrime.val)) := by
  have ht := valid hT he hf hc a b hd
  let _ : NeZero (modulus v T a b) := ⟨(modulus_pos ..).ne'⟩
  refine ⟨c.alphabet hn _ hd ht box.U box.exposes,?_⟩
  rw [depths,c.capacity_width hn _ hd ht,Shear.unitWidth]
  have hh : (n:ℝ) ≠ 0 := by positivity
  field_simp

open Jets Profile SectorTap

theorem book_full [Profiles] [Bose] [Degree.SegreTheory]
    (hT : Closed T) (he : v.e = 1) (hf : v.f = 1)
    (hc : c.v = label v T) (hn : 0 < n) (hd : d ≤ n)
    {Q : Type} [Fintype Q] {J : Sector} {p w : Page K Q n J}
    {B : WindowPrice.System K} {α β E δ : ℝ} {l : ℕ} [NeZero (support T ^ l)]
    (lower : Lower K) (hl : l ≤ b) (hα : α ≤ β)
    (hj : Route B (Context.ask K Q n J (widths v T n d a b) β) p w E)
    (red : Opening B (p.marker + outputs (Context.ask K Q n J (widths v T n d a b) β) p.typed)
      (p.base + J.mass*β*(Fintype.card Q*c.logSize (depths T n d a b)) - δ)) :
    J.mass * (α * (Fintype.card Q*c.logSize (depths T n d a b)) +
      (β-α) * (Fintype.card Q*n*Module.finrank ℚ K * log (support T ^ l : ℕ))) ≤
      w.calibration B (support T ^ l) α β + δ + E :=
  c.carry_full hn (depths T n d a b) lower (valid hT he hf hc a b hd)
    (fun i => (width_pos i).ne') (reserve hl) hα hj red

end Pool

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
