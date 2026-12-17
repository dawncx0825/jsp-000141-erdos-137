import UpChebRealTiles
import UpChebRealPortions

namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Real
open Erdos137.PrimeSplit Erdos137.Up.Calendar
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {G : ℕ}

def interval (x w : ℝ) (h : 0 < w) : Band :=
  ⟨exp x,exp (x+w),exp_pos _,exp_lt_exp.mpr (by linarith)⟩

theorem interval_length (x w : ℝ) (h : 0 < w) : (interval x w h).len = w := by
  rw [Band.len_eq]
  change log (exp _) - log (exp _) = _
  rw [log_exp,log_exp]
  ring

namespace Alphabet
variable {ι : Type} {ix : ι → Type} [∀ j, Fintype (ix j)]
    (s : ∀ j, Step v (ix j)) {κ t w : ℝ} (he : v.e = 1) (hf : v.f = 1)
    (x : (j : ι) → ix j → ℝ)
    (hw : 0 < w)
    (hl : log v.resPrime.val ≤ w)
    (low : ∀ j i, t * (padded G (interval (x j i) w hw)).hi ≤ κ * log v.resPrime.val)

def filler : Tiles s κ t :=
  single s he hf (fun j i => padded G (interval (x j i) w hw))
    (fun j i => by rw [padded_len,interval_length]; linarith [eps_pos G]) low

theorem filler_budget (j : ι) (i : ix j)
    (h : w ≤ log v.resPrime.val + (eps G)^2) :
    ∑ k, ((filler s he hf x hw hl low).B j i k).len ≤
      log v.resPrime.val + (2*eps G + (eps G)^2) := by
  change ∑ _ : Fin 1, (padded G (interval (x j i) w hw)).len ≤ _
  simp only [padded_len,interval_length,sum_const,Finset.card_univ,Fintype.card_fin,one_smul]
  linarith

end Alphabet
end
end Erdos137.Scalar.Frame.Cold.Prior
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Alphabet.filler_budget
