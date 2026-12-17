import GeomMuxPenalty
import GeomMuxBridge
import OAI.NumberTheory.Beal.Degree.Penalty
import OAI.NumberTheory.Beal.WindowProtocol.Fee

/- Adapted from OpenAI math d8a83e95 (Apache 2.0),
   OAI/NumberTheory/Beal/PowerPrice/Loss.lean.
   Calculate the actual loss of removing all marker costs from the
   routed trial, using the original typing on the duplicated slots. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Finset Filter Asymptotic PowerPrice Real
open scoped Classical BigOperators
variable {K F X J D : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
  [Finite X] [Nonempty X] [Fintype J] [Fintype D]
  {A : Env X} {N : ℕ} (P : Mux K A J D N)
  {e : K →+* F} {S : Gauss.System e} (Z : Gauss.Zoom S)

def routed (S : Gauss.System e) (T : ℝ) (n : ℕ) (i : D) (t : P.Term i) :=
  duplicate P ((chain (merge P e 1 T true n)).route
    (vars (P.Assign n) S.arena (slope P 1 T 0 n))) i t

theorem marker_price (hs : S.Valid) (v : FinPlace K) (T : ℝ) (f : ℕ → D → ℕ → ℝ)
    (hf : ∀ n s, f n s 0 = 0) :
    (mk Z.U fun j => S.coldPrice (chain (merge P e 1 T true (Z.b j))).trial
      (extend _ (slope P 1 T 0 (Z.b j)) (f (Z.b j)))) =
    mk Z.U fun j => (P.rig e 1 T true (Z.b j)).charge (S.lab (Z.cold v j)) S.arena.emb
      (routed P S T (Z.b j)) (f (Z.b j)) := by
  refine (mk_eq.mpr (Z.loss_cold hs v (fun n => (chain (merge P e 1 T true n)).trial)
    (fun n => extend _ (slope P 1 T 0 n) (f n)))).trans ?_
  apply congrArg
  funext j
  rw [Wired.price_eq _ (S.generic_lab _) _ (hf _)]
  change (merge P e 1 T true _).charge _ _ _ _ = _
  unfold Rig.charge Rig.body Rig.leg
  rw [merge_signal]
  rfl

def markerFee (C : ℝ) := ∑ i, G (exp (-2*C)) (0,P.weight i)

def markerDrop (S : Gauss.System e) (T C ε : ℝ) (b : ℕ) :=
  (chain (merge P e 1 T true b)).drop S (slope P 1 T 0 b) (Hermite.fee C ε b)

theorem marker_bound (hs : S.Valid) (v : FinPlace K) :
    ∀ᶠ T in atTop, ∀ C ε : ℝ, 0 < ε →
      (mk Z.U fun j => markerDrop P S T C ε (Z.b j)) ≤ const Z.U (ε * markerFee P C) := by
  have := Cone.costs
  have := bose
  have := Degree.penaltyTheory
  filter_upwards [eventually_gt_atTop 0,P.eventually_floorScore_lt one_pos 0 0] with T ht hq
  intro C ε hε
  have hfee (n : ℕ) : Hermite.fee (I := D) C ε n = charges (fun _ => 1) C n ε := by
    funext s k
    simp only [Hermite.fee,charges,one_mul]
  change mk Z.U (fun j => S.coldPrice (chain (merge P e 1 T true (Z.b j))).trial
    (extend _ (slope P 1 T 0 (Z.b j)) 0) -
    S.coldPrice (chain (merge P e 1 T true (Z.b j))).trial
    (extend _ (slope P 1 T 0 (Z.b j)) (Hermite.fee C ε (Z.b j)))) ≤ _
  simp_rw [hfee]
  rw [mk_sub, marker_price P Z hs v T (fun _ => 0) (fun _ _ => rfl),
    marker_price P Z hs v T (fun n => charges (fun _ => 1) C n ε) (fun _ _ => charges_zero ..)]
  refine uniform_marker_loss Z.U (Z.coldLab v).lab (fun j => Z.b j) Z.b_pos_real
    (Z.coldLab v).rate (fun j => P.rig e 1 T true (Z.b j)) P.sector
    (fun _ => P.rig_typed _ _ _ _ _) (fun _ => Mux.height_pos one_pos ht)
    (fun _ => rfl) (P.floorScore_pos one_pos ht) P.weight_pos
    (fun _ => mul_div_mul_left _ _ (Mux.height_pos one_pos ht).ne') S.arena.emb
    (fun j => routed P S T (Z.b j)) ?_ C hε
  intro j i t
  change (S.lab (Z.cold v j)).av _ < _
  rw [routed,merge_route P _ (S.generic_lab _),exp_lt_exp,neg_lt_neg_iff]
  exact div_lt_div_of_pos_right (hq i t) (Z.b_pos_real j)

end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.marker_bound
