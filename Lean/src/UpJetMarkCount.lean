import UpJetMarkRun
namespace Erdos137.Calibration.Edge.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Up Erdos137.Scalar.Frame Erdos137.Price Real
open scoped Classical BigOperators
noncomputable section
variable {K Λ σ : Type} [Field K] [NumberField K] {G n b : ℕ} {top : ℝ}


namespace Plan
open Erdos137.Up.Calendar
variable (L : Plan K σ G n b top)

theorem field_count {H B : ℕ} (u : JointPass K L.p L.t)
    (hix : ∀ j, Fintype.card (u.ix j) ≤ H)
    (hB : ∀ j i, u.tiles.n j i ≤ B) :
    (∑ j, ∑ i, u.tiles.n j i) ≤ Fintype.card L.ι * (H*B) := by
  calc
    _ ≤ ∑ _ : L.ι, H*B := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ ∑ _ : u.ix j, B := Finset.sum_le_sum fun i _ => hB j i
        _ = Fintype.card (u.ix j) * B := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (hix j)
    _ = _ := by simp

theorem list_count {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ)
    (h : ∀ u ∈ l, f u ≤ c) : (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,add_comm]
    exact Nat.add_le_add (ih (fun x hx => h x (.tail _ hx))) (h u (.head _))

theorem marker_bound {N H B : ℕ} (hzero : IsEmpty L.init.U)
    (hN : ∀ r z, (L.ds r z).length ≤ N)
    (hix : ∀ r z, ∀ u ∈ L.ds r z, ∀ j, Fintype.card (u.ix j) ≤ H)
    (hB : ∀ r z, ∀ u ∈ L.ds r z, ∀ j i, u.tiles.n j i ≤ B)
    (a : History G σ) :
    markerCount L.init (L.instructions a) ≤ G*(N*(Fintype.card L.ι*(H*B))) := by
  rw [markerCount,Fintype.card_eq_zero,Nat.zero_add]
  unfold instructions
  apply run_total L.ds a
  intro r z
  exact (list_count (L.ds r z) _ (Fintype.card L.ι*(H*B))
      fun u hu => L.field_count u (hix r z u hu) (hB r z u hu)).trans
    (Nat.mul_le_mul_right _ (hN r z))

set_option maxHeartbeats 1000000 in
/-- Size control in terms of the unexpanded parameters, with three entries
per padded interval and at most A leaf labels per tensor word and coordinate. -/
theorem physical_rows {N H B A : ℕ} {R : ℝ}
    (hzero : IsEmpty L.init.U)
    (hN : ∀ r z, (L.ds r z).length ≤ N)
    (hix : ∀ r z, ∀ u ∈ L.ds r z, ∀ j, Fintype.card (u.ix j) ≤ H)
    (hB : ∀ r z, ∀ u ∈ L.ds r z, ∀ j i, u.tiles.n j i ≤ B*3)
    (hA : Fintype.card L.ι ≤ b * Fintype.card (Fin G → Fin n) * A)
    (hR₁ : (↑(G*N:ℕ):ℝ) ≤ R)
    (hR₂ : (↑(G*N*A*H*B*3:ℕ):ℝ) ≤ R)
    (hb : L.F.b = RingOfIntegers.basis K)
    (hm : ∀ j, (L.S j).mass = angular G)
    (hs : 32*(log G)^4 ≤ L.F.ℓ)
    (ht : L.t = (G:ℝ)^300)
    (hc : CircuitBounds L.F (R^3)) (hv : conversion K ≤ R)
    (hp : ∀ r z, ∀ u ∈ L.ds r z, log u.v.resPrime.val ≤ R)
    (hstart : ∀ j (x : L.init.X) (τ : K →+* ℂ), ‖τ (L.init.f j x)‖ ≤ exp R)
    (hfac : ∀ r z, ∀ u ∈ L.ds r z, ∀ j (τ : K →+* ℂ), ‖τ (u.s j).factor‖ ≤ exp R)
    (a : History G σ) : Physical L.init (L.instructions a) L.F G R := by
  refine ⟨hb,hm,hs,ht,hc,hv,?_,?_,hstart,?_,?_⟩
  · exact (Nat.cast_le.mpr (run_length L.ds a N hN G)).trans hR₁
  · intro u hu
    obtain ⟨r,z,_,_,h⟩ := run_member L.ds a G u hu
    exact hp r z u h
  · intro u hu
    obtain ⟨r,z,_,_,h⟩ := run_member L.ds a G u hu
    exact hfac r z u h
  · have bound : markerCount L.init (L.instructions a) ≤
        (G*N*A*H*B*3)*(b*Fintype.card (Fin G → Fin n)) := by
      refine (L.marker_bound hzero hN hix hB a).trans ?_
      calc
        _ ≤ G*(N*((b*Fintype.card (Fin G → Fin n)*A)*(H*(B*3)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hA))
        _ = _ := by ring
    refine (Nat.cast_le.mpr bound).trans ?_
    rw [Nat.cast_mul,Nat.cast_mul b]
    exact mul_le_mul_of_nonneg_right hR₂ (by positivity)

end Plan
end
end Erdos137.Calibration.Edge.Joint
open Erdos137.Calibration.Edge.Joint
#print axioms Plan.marker_bound
#print axioms Plan.physical_rows
