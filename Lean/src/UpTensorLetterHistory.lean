import UpTensorLetterMid
namespace Erdos137.Calibration.Edge
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open scoped Classical BigOperators
noncomputable section
variable {K Λ σ : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Profiles]
    {G n b : ℕ} [NeZero n] [NeZero b] (W : WindowPrice.System K)
    (P : History G σ → Packets K Λ G n b) (l : Λ) (rate : ℝ)
    {H D ρ : ℝ}
    (grow : ∀ (p : Fin G) (a : History G σ), (∀ q, a q = none ↔ p.val ≤ q.val) →
      ∀ z : σ, GrowthStep p (P a) (P (Function.update a p (some z))) D H ρ)

def Filled (i : ℕ) (a : History G σ) := ∀ q, a q = none ↔ i ≤ q.val

include grow in
theorem propagate {t : ℝ} (ht : t ≤ D+G*H) (i : ℕ) (hi : i ≤ G)
    (a : History G σ) (ha : Filled i a) :
    Packets.error W (P (fun _ => none)) l rate t - i*ρ ≤ Packets.error W (P a) l rate t := by
  induction i generalizing a with
  | zero =>
    have h : a = fun _ => none := funext fun q => (ha q).mpr (Nat.zero_le _)
    simp [h]
  | succ i ih =>
    let p : Fin G := ⟨i,hi⟩
    have hp : a p ≠ none := fun h => Nat.not_succ_le_self i ((ha p).mp h)
    obtain ⟨s,hs⟩ := Option.ne_none_iff_exists.mp hp
    let a' := Function.update a p none
    have hu : Filled i a' := by
      intro q
      by_cases e : q = p
      · subst q; simp [a',p]
      have hn : q.val ≠ i := fun hh => e (Fin.ext hh)
      unfold a'
      rw [Function.update_of_ne e,ha q]
      omega
    have he : Function.update a' p (some s) = a := by
      simp [a',← hs]
    have h := error_step W l rate (grow p a' hu s) ht
    rw [he] at h
    rw [Nat.cast_succ,add_mul,one_mul,← sub_sub]
    exact (sub_le_sub (ih (by omega) a' hu) le_rfl).trans h

include grow in
theorem full_interval {top ε η : ℝ} (ht : 0 < top) (hd : top/2 ≤ D+G*H)
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (i : ℕ) (hi : i ≤ G) (a : History G σ) (ha : Filled i a)
    (hw : 0 < (P a).ω)
    (h0 : Packets.error W (P a) l rate 0 ≤ ε)
    (h1 : Packets.error W (P a) l rate top ≤ ε)
    (hm : -η ≤ Packets.error W (P (fun _ => none)) l rate (top/2))
    {x : ℝ} (hx : x ∈ Set.Icc 0 top) :
    |Packets.error W (P a) l rate x| ≤ ε + 2*(η + G*ρ) := by
  refine reflected_bound ht (by positivity) (Packets.error_convex W _ l rate top hw) h0 h1 ?_ hx
  have hh := propagate W P l rate grow hd i hi a ha
  linarith only [hh, hm, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i:ℝ) ≤ G) hρ]

end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.propagate
#print axioms Erdos137.Calibration.Edge.full_interval
