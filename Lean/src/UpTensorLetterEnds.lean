import UpTensorLetterThree
namespace Erdos137.Calibration.Edge
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open scoped Classical BigOperators
noncomputable section
variable {K Λ σ α β : Type} [Field K] [NumberField K] [Profiles] {G n b : ℕ}
    (W : WindowPrice.System K) (A : Packets K Λ G n b) (l : Λ)
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    (H : ℝ) (k : ℕ)

namespace Packets

def modular : Test K A.A :=
  ∑ u, ∑ j, Test.tap ⟨A.c u,datum (m:=fun _ : Fin G => n) (A.Φ u) j,
    (A.typed u j).mono (A.c u).le,k⟩ H

theorem modular_le :
    (A.modular H k).read L ≤ (A.modular H 0).read L := by
  simp only [modular,Test.read_sum,Test.read_tap]
  refine Finset.sup_mono_fun fun u _ => Finset.sup_mono_fun fun j _ =>
    Read.le_iff.mpr fun V z hz => ?_
  rw [Tap.sees_read] at hz ⊢
  exact ⟨hz.1,hz.2.dvd (dvd_zero _)⟩

theorem modular_zero (T : Test K A.A) : (A.modular 0 k).read L ≤ T.read L := by
  simp only [modular,Test.read_sum,Test.read_tap]
  refine Finset.sup_le fun u _ => Finset.sup_le fun j _ => Read.le_iff.mpr fun V z hz => ?_
  rw [Tap.sees_read]
  have hd := hz.assigns.zero.map (fun _ x => datum (m:=fun _ : Fin G => n) (A.Φ u) j x)
  exact ⟨hz.assigns,World.hasTapMod_of_at (a:=0)
    (hz.assigns.typed (.of_forall fun _ => (A.typed u j).mono (A.c u).le)) hd
    hd (by simp)⟩

def divisor := (b:ℝ) * (Fintype.card (Fin G → Fin n):ℝ) * A.ω

theorem at_zero (rate : ℝ) : A.error W l rate 0 = W.C.cost (A.T l) / A.divisor - A.base l := by
  have h : W.C.cost (A.T l + A.modular 0 0) = W.C.cost (A.T l) := by
    refine W.C_transfer.cost_congr fun L => ?_
    rw [Test.read_add,sup_eq_left.mpr (A.modular_zero L 0 (A.T l))]
  unfold error
  rw [zero_mul,sub_zero,← h]
  rfl

theorem at_top (rate : ℝ) (T : Test K A.A) (h : A.T l = T + A.modular H k) :
    A.error W l rate H =
      W.C.cost (T + A.modular H 0) / A.divisor - A.base l - H * rate := by
  have he : W.C.cost (A.T l + A.modular H 0) = W.C.cost (T + A.modular H 0) := by
    rw [h]
    refine W.C_transfer.cost_congr fun L => ?_
    simp only [Test.read_add,sup_assoc,sup_eq_right.mpr (A.modular_le L H k)]
  rw [← he]
  rfl

def prefixRate (K : Type) [Field K] [NumberField K] (m : ℕ) :=
  ∑ _ : K →+* ℂ, Real.log m

theorem endpoints (C : Menu K α β σ G n) (m : Λ → ℕ) (T : Test K A.A)
    (base ε : ℝ)
    (shape : ∀ l, A.T l = T + A.modular H (m l))
    (prices : ∀ l, A.base l = base + H * prefixRate K (m l))
    (low : ∀ l, W.C.cost (A.T l) / A.divisor ≤ A.base l + ε)
    (high : W.C.cost (T + A.modular H 0) / A.divisor ≤ base + H * C.slope 1 + ε) :
    A.error W l (C.slope (m l)) 0 ≤ ε ∧ A.error W l (C.slope (m l)) H ≤ ε := by
  have h : C.slope (m l) = C.slope 1 - prefixRate K (m l) := by
    simp only [Menu.slope,prefixRate,sum_sub_distrib,Nat.cast_one,Real.log_one,sub_zero]
    ring
  constructor
  · rw [A.at_zero]
    linarith only [low l]
  rw [A.at_top W l H (m l) _ T (shape l), prices,h]
  linarith only [high]

theorem prefix_taps {T : Test K A.A} (shape : A.T l = T + A.modular H k)
    (V : World L.series) (x : V.Val (fun _ => A.Y)) (hx : V.Sees ((A.T l).read L) x)
    (u : Fin b) (j : Fin G → Fin n) :
    V.HasTapMod (A.c u) H k (fun t w => datum (m:=fun _ : Fin G => n) (A.Φ u) j (x t w)) := by
  rw [shape,Test.read_add,World.sees_sup] at hx
  have h := hx.2
  simp only [modular,Test.read_sum,World.sees_finset_sup,Test.read_tap,Tap.sees_read,
    mem_univ,forall_true_left] at h
  exact (h.2 u).2 j |>.2

end Packets
end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.Packets.at_zero
#print axioms Erdos137.Calibration.Edge.Packets.at_top
#print axioms Erdos137.Calibration.Edge.Packets.endpoints
#print axioms Erdos137.Calibration.Edge.Packets.prefix_taps
