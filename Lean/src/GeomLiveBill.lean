import GeomLiveNoise

/- The energy contributed by every occupied sheet, for the actual
   assignment space and at any extension of the given embedding. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Clock Hermite Real NumberField
open scoped Classical BigOperators
attribute [local instance] seedFinite signalFinite noiseFinite
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n q : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] [Nonempty X] (v : InfinitePlace E)
  (τ : AlgebraicClosure E →+* ℂ) (b : ℕ) (s : part G D n q)

def sheetBill (s : WindowProtocol (D ⊕ G.Col) n) :=
  (G.group m.1).gain κ ((G.mux P).factor g s) * (G.group m.1).nodeBill hk m.2 v.embedding

set_option maxHeartbeats 650000 in
theorem sheet_estimate (he : τ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding) :
    (𝔼 x : ((G.mux P).grid g n).Assign b, (pieceSplit G m hk v).node.localCost
      (place G P g m hk v (obs G P g m v τ x) s)) / 2 ≤ sheetBill G P g m hk v s.val := by
  let F := fun _ : Fin (G.group m.1).J.N => fun u : Seed b => τ (Seed.value (AlgebraicClosure E) u)
  let H := fun a w => (pieceSplit G m hk v).node.localCost
    ((↑(√((G.group m.1).gain κ ((G.mux P).factor g s.val))):ℂ) •
      (G.group m.1).noisy hk m.2 v.embedding F a w)
  refine le_trans (le_of_eq ?_) ((G.group m.1).copy_noise hk ((G.mux P).factor g s.val)
    (mass_positive G m) m.2 v.embedding F (fun _ _ => Seed.norm_embedding_value _ τ _))
  refine congrArg (fun a : ℝ => a / 2) ?_
  refine Eq.trans ?_ (Eq.trans (Joint.Noise.marginal s.val (seedAt G P g m s) H) ?_)
  · refine expect_congr ?_ (fun x _ => congrArg (pieceSplit G m hk v).node.localCost
      (place_obs G P g m hk v τ s he x))
    ext; simp
  refine expect_congr ?_ (fun _ _ => expect_congr ?_ (fun _ _ => rfl)) <;> ext <;> simp

omit [Fintype X] [Nonempty X] in
theorem parts (f : WindowProtocol (D ⊕ G.Col) n → ℝ) :
    (∑ q ∈ range (last (D ⊕ G.Col) n + 1), ∑ s : part G D n q, f s.val) = ∑ s, f s := by
  have ha (q : ℕ) : (∑ s : part G D n q, f s.val) =
      ∑ s, if Clock.level s = q then f s else 0 := by
    rw [← sum_filter]
    exact sum_attach (Clock.slice (D ⊕ G.Col) n q) f
  simp_rw [ha]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single (Clock.level s)]
  · simp
  · intro a _ h; simp [h.symm]
  intro h; exact False.elim (h (mem_range.mpr (Nat.lt_succ_of_le (Clock.level_le s))))

def occupied (x : ((G.mux P).grid g n).Assign b) (q : ℕ) :=
    (liveNode G (D := D) m hk v n q).localCost
      (loader G P g m hk v n q (obs G P g m v τ x))

theorem occupied_cost (he : τ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding)
    (n : ℕ) :
    (𝔼 x : ((G.mux P).grid g n).Assign b,
      ∑ q ∈ range (last (D ⊕ G.Col) n + 2), occupied G P g m hk v τ b x q) / 2 ≤
      ∑ s : WindowProtocol (D ⊕ G.Col) n, sheetBill G P g m hk v s := by
  have h0 (x : ((G.mux P).grid g n).Assign b) : occupied G P g m hk v τ b x 0 = 0 := by
    simp [occupied,loader,Node.localCost,dot]
  rw [← parts G]
  simp only [sum_range_succ' _ (last (D ⊕ G.Col) n + 1),h0,add_zero,expect_sum_comm,Finset.sum_div]
  refine sum_le_sum fun q _ => ?_
  simp only [occupied,local_energy,expect_sum_comm,Finset.sum_div]
  exact sum_le_sum fun s _ => sheet_estimate G P g m hk v τ b s he

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.occupied_cost
