import UpTensorJoinPay
namespace Erdos137.Calibration.Edge.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Output
open scoped Classical BigOperators
noncomputable section
variable {K Λ σ : Type} [Field K] [NumberField K] {G n b : ℕ} {J : Sector}
namespace Plan
variable {top ρ : ℝ} (L : Plan K σ G n b top)
    (k : Λ → ℕ) (base : History G σ → ℝ)
    [Profiles] [IsGalois ℚ K] [NeZero b] [NeZero n] (W : WindowPrice.System K)
    (hc : L.Charges k base ρ) (l : Λ) (rate : ℝ)

include hc in
theorem propagate {t : ℝ} (ht : t ≤ top) (i : ℕ) (hi : i ≤ G)
    (a : History G σ) (ha : Filled i a) :
    Packets.error W (L.family k base (fun _ => none)) l rate t - i*ρ ≤ Packets.error W (L.family k base a) l rate t := by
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
    have h := L.step_error k base a' p s W hc hu l rate ht
    rw [he] at h
    rw [Nat.cast_succ,add_mul,one_mul,← sub_sub]
    exact (sub_le_sub (ih (by omega) a' hu) le_rfl).trans h

include hc in
theorem full_interval {ε η : ℝ} (ht : 0 < top)
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (i : ℕ) (hi : i ≤ G) (a : History G σ) (ha : Filled i a)
    (h0 : Packets.error W (L.family k base a) l rate 0 ≤ ε)
    (h1 : Packets.error W (L.family k base a) l rate top ≤ ε)
    (hm : -η ≤ Packets.error W (L.family k base (fun _ => none)) l rate (top/2))
    {x : ℝ} (hx : x ∈ Set.Icc 0 top) :
    |Packets.error W (L.family k base a) l rate x| ≤ ε + 2*(η + G*ρ) := by
  refine reflected_bound ht (by positivity) (Packets.error_convex W (L.family k base a) l rate top L.pos) h0 h1 ?_ hx
  have hh := L.propagate k base W hc l rate (show top/2 ≤ top by linarith) i hi a ha
  linarith only [hh, hm, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i:ℝ) ≤ G) hρ]

end Plan
end
end Erdos137.Calibration.Edge.Joint
open Erdos137.Calibration.Edge.Joint
#print axioms Plan.propagate
#print axioms Plan.full_interval
