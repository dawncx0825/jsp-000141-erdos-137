import ScalarFramePriorStep
import OAI.NumberTheory.Beal.WindowPrice.Price
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

variable {Y : Type} [Finite Y] [Nonempty Y] {N : Env Y}
  {P : Shadow.Stage K A} (p : Product P) (Q : Shadow.Stage K (A.prod N))

open Profile
variable {S : Test K P.env} {D : Test K N} {U : Test K Q.env} {δ : ℝ}

structure Update (v : FinPlace K) (κ : ℝ) (S : Test K P.env) (D : Test K N)
    (U : Test K Q.env) (δ : ℝ) : Prop where
  old : Robust P
  fresh : Robust Q
  present : ∀ L : ScaledModel v κ, Q.aux.read L ≤ U.read L
  decode : ∀ L : ScaledModel v κ, ∃ R : Read L.series (fun _ => P.env),
    (S.read L).UB R (Asymptotic.const L.U δ) ∧ Supply p Q R (D.read L) (U.read L)

variable [Profiles]

theorem warm (B : TestPrice K) (hb : B.At v κ) (h : Update p Q v κ S D U δ) :
    B.cost S - P.base + B.cost D ≤ B.cost U - Q.base + P.err + δ := by
  transfer_price hb
  intro L
  reduce_test_cost L
  obtain ⟨R,hR,hs⟩ := h.decode L
  exact step p Q h.old h.fresh (h.present L) hR hs

theorem cold (B : WindowPrice.System K) (hk : 0 < κ) (hs : S.Pure) (hd : D.Taps)
    (hu : U.Pure) (h : Update p Q v κ S D U δ) :
    B.C.cost S - P.base + B.C.cost D ≤ B.C.cost U - Q.base +
      (P.err + δ + κ * (S.fee / v.place.weight)) := by
  have hw := warm p Q _ (B.W_transfer v hk) h
  rw [B.taps v hk hd] at hw
  linarith only [hw,B.dom v hk hu,B.pf_single v hk hs]

theorem compare (B : WindowPrice.System K) (hk : 0 < κ) (hs : S.Pure) (hd : D.Taps)
    (hu : U.Pure) (h : Update p Q v κ S D U δ)
    {b b' ε : ℝ} (hb : b' - b ≤ B.C.cost D + ε) :
    B.C.cost S - P.base - b ≤ B.C.cost U - Q.base - b' +
      (P.err + δ + κ * (S.fee / v.place.weight) + ε) := by
  linarith only [cold p Q B hk hs hd hu h,hb]

end
end Erdos137.Scalar.Frame.Cold.Prior
