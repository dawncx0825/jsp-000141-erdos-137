import PriceSharedLayer
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open Scalar Erdos137.Scalar.Frame
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {E : Type}
  [Field E] [NumberField E] [IsGalois ℚ E]
  {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]
  (v : FinPlace E) (V : α → Actual E) (r : ℕ) (X t : ℝ)
  (d : Branch E r → β → ℕ) (z : α → 𝓞 E)
  (Y : γ → β → 𝓞 E) (a : α → γ)
  (Z : Branch E r → β → β → 𝓞 E) (k : Branch E r → β → 𝓞 E)
  (o : β → ℕ) (fee : Branch E r → ℝ)

def SharedTogether :=
  ∃ (N : ℕ) (lag : β → ℝ), ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} {b : Budget v.resPrime} {P : Prism v.resPrime E}
      (T : Jets.Frame L P b) (I : Sector) (D : Band) (U : ℝ)
      (τ ν : β → ℝ) (δ : γ ⊕ β → ℝ) (A : BProbe L I (fun _ => (γ ⊕ β) → b.alphabet E)),
      r ≤ b.shifts → 2*N ≤ b.n → 0 ≤ U → D.hi * U ≤ b.energy →
      (∀ i, 0 ≤ τ i ∧ τ i ≤ ν i ∧ ν i ≤ U) →
      (∀ i, lag i ≤ D.lo * (ν i - τ i)) →
      gridTap I (v.resPrime.val^b.n) Y δ ≤ A →
      (∀ c i, rowJet T I (realSlot v c) (d c i) (Strip.rect b D (τ i))
        (modForm _ (rightPad (α:=γ) (Z c i))) ≤ A) →
      (∀ j i, ν j ≤ δ (.inl (a i))) →
      (∀ j i, o i < o j → ν j ≤ δ (.inr i)) →
      (actualRegister v T I V r X t (sources v (b:=b) a β) D U).defect A ≤
        ∑ c, accountLayer v V r X t d z k fee D U τ c

theorem shared_together (h : ∀ c, SharedByLayer (realSlot v c) (fun i => marks v r X t (V i) c)
    (d c) z Y a (Z c) (k c) o (fee c)) :
    SharedTogether v V r X t d z Y a Z k o fee := by
  unfold SharedByLayer at h
  choose N lag hh using h
  refine ⟨univ.sup N,fun i => ∑ c, max 0 (lag c i),?_⟩
  intro ι u L b P T I D U τ ν δ A hr hn hu hb ht hl ha hz hy ho
  refine (defect_mono (all_le v V r X t a T I D U)
    (Finset.sup_const_le (s:=(univ : Finset (Branch E r))) (a:=A))).trans ?_
  refine (defect_finset_sup _ _ _).trans (sum_le_sum fun c _ => ?_)
  have h₁ : (realSlot v c).1 ≤ b.shifts := (Nat.le_of_lt_succ c.1.isLt).trans hr
  have h₂ : 2*N c ≤ b.n := (Nat.mul_le_mul_left _ (le_sup (f:=N) (mem_univ c))).trans hn
  have h₃ (i) : lag c i ≤ D.lo * (ν i-τ i) :=
    (le_max_right 0 _).trans ((single_le_sum (f:=fun c => max 0 (lag c i))
      (fun _ _ => le_max_left _ _) (mem_univ c)).trans (hl i))
  exact hh c T I D U τ ν δ A h₁ h₂ hu hb ht h₃ ha (hz c) hy ho

end
end Erdos137.Price
#print axioms Erdos137.Price.shared_together

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift.Band Sink Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal ProbeCalculus Cone
open NumberField Finset Module Erdos137.Up Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  {w k : ℕ} (hw : 2*Z ≤ k*w) {t : ℝ} (ht : (X:ℝ) ≤ t) {u : E} {hu : u^2=3}
  (P : Layout (family hζ hm hf hF Y A hd) Q r q w k t
    (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))



variable {γ : Type} [Fintype γ] [DecidableEq γ]

set_option maxHeartbeats 1600000 in
include d hw ht in
theorem shared_applied (l : ℕ) (σ : Gal(E/ℚ)) {v : ℝ} (hv : 1 ≤ v)
    (z : Fin 2 → 𝓞 E) {a : E} (hz : (z 0:E) ≠ 0) (ha : (z 1:E) = (z 0:E)*a)
    (hA : ∀ x, A x = Up.markMatrix a x) (w₀ : FinPlace E) (b : ℕ)
    (c : Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k → 𝓞 E)
    (G : γ → Coordinates (2*(r*q)) (Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k) → 𝓞 E)
    (e : Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k → γ)
    (hc : ∀ i, (c i:E) ≠ 0)
    (hG : ∀ i j, (G (e i) j:E) = (c i:E) * rows P l i j) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := Erdos137.Up.entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    let m := fun i => spanLines r n (Fintype.card (C.J i))
    let L := splitCount (hu:=hu) P
    let o := position m k L
    let θ := (baseEquiv hF).symm σ
    let M₀ := selectedOrder (r*q) X θ.2 hv
    let d₀ := Sum.elim M₀ (fun j => cutVal t σ v (U j))
    SharedByLayer (b,slotMap w₀ σ) (fun i => cutVal t σ v (V i)) d₀ c G e
      (paidRow θ.1 z d₀) (rowDen θ.1 z) (fun j => o (part j))
      (factorCharge (hu:=hu) P l w₀ σ v) := by
  intro C act n V U m L o θ M₀ d₀
  let _ := reading o (pos_injective L) (n+1)
  obtain ⟨R,x,W,he,hw',hcut⟩ := paid_route (hu:=hu) d hw ht P l σ hv z ha hA
  refine shared_by_layer (b,slotMap w₀ σ) (fun i => cutVal t σ v (V i)) d₀ c G e
    (paidRow θ.1 z d₀) (rowDen θ.1 z) (fun j => o (part j))
    (factorCharge (hu:=hu) P l w₀ σ v) Z (rows P l) W (rowDen_ne θ.1 z hz)
    (quoteFactor (hu:=hu) P l σ hv) (fun j hj => (hcut j hj).1)
    (fun j hj => (hcut j hj).2) hc hG he hw' ?_
  intro N hN
  rw [factorCharge,dite_eq_left hv]
  exact quote_sum_extend (hu:=hu) P l σ hv w₀ hN

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.shared_applied

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift.Band Sink Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal ProbeCalculus Cone
open NumberField Finset Module Erdos137.Up Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  {w k : ℕ} (hw : 2*Z ≤ k*w) {t : ℝ} (ht : (X:ℝ) ≤ t) {u : E} {hu : u^2=3}
  (P : Layout (family hζ hm hf hF Y A hd) Q r q w k t
    (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))



variable {γ : Type} [Fintype γ] [DecidableEq γ]

set_option maxHeartbeats 1600000 in
include d hw ht in
theorem shared_combined (l : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₀ ≤ 1)
    (z : Fin 2 → 𝓞 E) {a : E} (hz : (z 0:E) ≠ 0) (ha : (z 1:E) = (z 0:E)*a)
    (hA : ∀ x, A x = Up.markMatrix a x) (w₀ : FinPlace E) (D : ℕ)
    (c : Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k → 𝓞 E)
    (G : γ → Coordinates (2*(r*q)) (Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k) → 𝓞 E)
    (e : Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k → γ)
    (hc : ∀ i, (c i:E) ≠ 0)
    (hG : ∀ i j, (G (e i) j:E) = (c i:E) * rows P l i j) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := Erdos137.Up.entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    let m := fun i => spanLines r n (Fintype.card (C.J i))
    let L := splitCount (hu:=hu) P
    let o := position m k L

    let θ (j : Price.Branch E D) := (baseEquiv hF).symm j.2
    let M₀ (j : Price.Branch E D) :=
      selectedOrder (r*q) X (θ j).2 (level_ge w₀ ht₀ ht₁ j.1.val)
    let d₀ (j : Price.Branch E D) := Sum.elim (M₀ j) (fun i => marks w₀ D t t₀ (U i) j)
    SharedTogether w₀ V D t t₀ d₀ c G e
      (fun j => paidRow (θ j).1 z (d₀ j)) (fun j => rowDen (θ j).1 z) (fun i => o (part i))
      (fun j => factorCharge (hu:=hu) P l w₀ j.2 ((w₀.resPrime.val:ℝ)^j.1.val/t₀)) := by
  intro C act n V U m L o θ M₀ d₀
  apply shared_together
  intro j
  exact shared_applied (hu:=hu) d hw ht P l j.2 (level_ge w₀ ht₀ ht₁ j.1.val)
    z hz ha hA w₀ j.1.val c G e hc hG

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.shared_combined

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open Scalar Erdos137.Scalar.Frame Erdos137.Relative
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ E]
  (v : FinPlace E) {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Jets.Frame L P b) (I : Sector)
  {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
  {m : α → ℕ} {k n : ℕ}
  (V U : Whole m k → Actual E) (r : ℕ) (X t : ℝ)
  (d : Branch E r → Fin (n+1) → ℕ) (g : Branch E r → Gal(E/F))
  (z : Fin 2 → 𝓞 E)
  (Y : γ → Fin (n+1) ⊕ Whole m k → 𝓞 E) (a : Whole m k → γ)
  (o : Fin (n+1) ⊕ Whole m k → ℕ) (C : ℝ)

def SharedLow :=
  ∃ (N : ℕ) (lag : Fin (n+1) ⊕ Whole m k → ℝ), ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} {b : Budget v.resPrime} {P : Prism v.resPrime E}
      (T : Jets.Frame L P b) (I : Sector) (D : Band) (H : ℝ)
      (τ ν : Fin (n+1) ⊕ Whole m k → ℝ) (δ : γ ⊕ Fin (n+1) ⊕ Whole m k → ℝ)
      (A : BProbe L I (fun _ => (γ ⊕ Fin (n+1) ⊕ Whole m k) → b.alphabet E)),
      r ≤ b.shifts → 2*N ≤ b.n → 0 ≤ H → D.hi * H ≤ b.energy →
      (∀ i, 0 ≤ τ i ∧ τ i ≤ ν i ∧ ν i ≤ H) →
      (∀ i, lag i ≤ D.lo * (ν i - τ i)) →
      gridTap I (v.resPrime.val^b.n) Y δ ≤ A →
      (∀ j i, ν j ≤ δ (.inl (a i))) →
      (∀ j i, o i < o j → ν j ≤ δ (.inr i)) →
      (actualRegister v T I V r X t (sources v (b:=b) a (Fin (n+1) ⊕ Whole m k)) D H).defect
        ((lowAux v T I (γ:=γ) U r X t D τ ⊔ lowMain v T I (γ:=γ) r d g z D τ) ⊔ A) ≤
      (∑ c, rowFee (plan v U r X t d c) τ D H) + D.width*C

set_option maxHeartbeats 1100000 in
theorem shared_low_of_together (w : Whole m k → 𝓞 E) (fee : Branch E r → ℝ)
    (h : SharedTogether v V r X t (plan v U r X t d) w Y a
      (fun c => paidRow (g c) z (plan v U r X t d c)) (fun c => rowDen (g c) z) o fee)
    (he : ∀ D H τ, (∑ c, accountLayer v V r X t (plan v U r X t d) w
      (fun c => rowDen (g c) z) fee D H τ c) =
      (∑ c, rowFee (plan v U r X t d c) τ D H) + D.width*C) :
    SharedLow v V U r X t d g z Y a o C := by
  obtain ⟨N,lag,h⟩ := h
  refine ⟨N,lag,?_⟩
  intro ι u L b P T I D H τ ν δ A hr hn hh hb ht hl hA ha ho
  rw [← he]
  exact h T I D H τ ν δ _ hr hn hh hb ht hl (hA.trans le_sup_right)
    (fun c i => (exit_main v T I (γ:=γ) U r X t d g z D hr τ c i).trans le_sup_left) ha ho

end
end Erdos137.Price
#print axioms Erdos137.Price.shared_low_of_together

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift.Band Sink Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal ProbeCalculus Cone
open NumberField Finset Module Erdos137.Up Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  {w k : ℕ} (hw : 2*Z ≤ k*w) {t : ℝ} (ht : (X:ℝ) ≤ t) {u : E} {hu : u^2=3}
  (P : Layout (family hζ hm hf hF Y A hd) Q r q w k t
    (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))



variable {γ : Type} [Fintype γ] [DecidableEq γ]

omit [IsGalois ℚ E] in
private theorem shared_change_decision {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq γ] {inst : DecidableEq β} {inst' : DecidableEq β}
    {v : FinPlace E} {V : α → Actual E} {r : ℕ} {X t : ℝ}
    {d : Price.Branch E r → β → ℕ} {z : α → 𝓞 E} {Y : γ → β → 𝓞 E} {a : α → γ}
    {Z : Price.Branch E r → β → β → 𝓞 E} {k : Price.Branch E r → β → 𝓞 E}
    {o : β → ℕ} {fee : Price.Branch E r → ℝ}
    (h : @SharedTogether _ _ _ _ _ _ _ _ inst _ _ v V r X t d z Y a Z k o fee) :
    @SharedTogether _ _ _ _ _ _ _ _ inst' _ _ v V r X t d z Y a Z k o fee := by
  have h₁ : inst = inst' := Subsingleton.elim _ _
  subst inst
  exact h

set_option maxHeartbeats 650000 in
include d hw ht in
theorem shared_actual_low (l : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₀ ≤ 1)
    (z : Fin 2 → 𝓞 E) {a : E} (hz : (z 0:E) ≠ 0) (ha : (z 1:E) = (z 0:E)*a)
    (hA : ∀ x, A x = Up.markMatrix a x) (w₀ : FinPlace E) (D : ℕ)
    (c : Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k → ℕ)
    (G : γ → Coordinates (2*(r*q)) (Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k) → 𝓞 E)
    (e : Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k → γ)
    (hc : ∀ i, ((c i:𝓞 E):E) ≠ 0)
    (hG : ∀ i j, (G (e i) j:E) = ((c i:𝓞 E):E) * rows P l i j) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := Erdos137.Up.entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    let m := fun i => spanLines r n (Fintype.card (C.J i))
    let L := splitCount (hu:=hu) P
    let o := position m k L

    let θ (j : Price.Branch E D) := (baseEquiv hF).symm j.2
    let M₀ (j : Price.Branch E D) :=
      selectedOrder (r*q) X (θ j).2 (level_ge w₀ ht₀ ht₁ j.1.val)
    let d₀ (j : Price.Branch E D) := Sum.elim (M₀ j) (fun i => marks w₀ D t t₀ (U i) j)

    let C₀ := scaledDetRate (hu:=hu) P l act V c w₀ D t t₀ +
       Price.clearCost w₀ D d₀ (fun j => rowDen (m:=m) (k:=k) (n:=n) (θ j).1 z)
    (∀ j, (∑ i, (marks w₀ D t t₀ (V i) j:ℝ)) = ∑ i, (d₀ j i:ℝ)) ∧
      SharedLow (m:=m) (k:=k) (n:=n) w₀ V U D t t₀ M₀ (fun j => (θ j).1) z G e (fun i => o (part i)) C₀ := by
  intro C act n V U m L o θ M₀ d₀ C₀
  have h₁ := shared_combined (hu:=hu) d hw ht P l ht₀ ht₁ z hz ha hA w₀ D (fun i => c i) G e hc hG
  have h₂ := ledger (hu:=hu) P l w₀ D ht₀ ht₁ V c d₀ (fun j => rowDen (m:=m) (k:=k) (n:=n) (θ j).1 z)
  refine ⟨consistent (hu:=hu) d hw ht P l ht₀ ht₁ z ha hA w₀ D,?_⟩
  exact shared_low_of_together (m:=m) (k:=k) (n:=n) w₀ V U D t t₀ M₀ (fun j => (θ j).1) z G e (fun i => o (part i)) C₀
    (fun i => c i) (fun j => factorCharge (hu:=hu) P l w₀ j.2 ((w₀.resPrime.val:ℝ)^j.1.val/t₀))
    (shared_change_decision h₁) h₂

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.shared_actual_low
