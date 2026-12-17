import PriceSharedGraph
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open Scalar Erdos137.Scalar.Frame Erdos137.Relative
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ E]
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Algebra K E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Jets.Frame L P b) (I : Sector)
  {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
  {m : α → ℕ} {k n : ℕ}
  (V U : Whole m k → Actual E) (r : ℕ) (X t : ℝ)
  (d : Branch E r → Fin (n+1) → ℕ) (g : Branch E r → Gal(E/F))
  (z : Fin 2 → 𝓞 E)
  (Y : γ → Fin (n+1) ⊕ Whole m k → 𝓞 E) (a : Whole m k → γ)
  (o : Fin (n+1) ⊕ Whole m k → ℕ) (C : ℝ)

set_option maxHeartbeats 1500000 in
include hm hg hu in
theorem shared_bonus_probe (ha : Function.Injective a) (h : SharedLow v V U r X t d g z Y a o C)
    (hmass : ∀ j, (∑ i, (marks v r X t (V i) j:ℝ)) = ∑ i, (plan v U r X t d j i:ℝ)) :
    ∃ (N : ℕ) (lag : Fin (n+1) ⊕ Whole m k → ℝ), ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} {b : Budget v.resPrime} {P : Prism v.resPrime E}
      (T : Jets.Frame L P b) (I : Sector) (D : Band) (R H : ℝ)
      (τ ν : Fin (n+1) ⊕ Whole m k → ℝ) (δ : γ ⊕ Fin (n+1) ⊕ Whole m k → ℝ)
      (A : BProbe L I (fun _ => (γ ⊕ Fin (n+1) ⊕ Whole m k) → b.alphabet E))
      (s e l : ℕ), s ≠ 0 →
      r ≤ b.shifts → 2*N ≤ b.n → 0 ≤ R → R ≤ H → D.hi * H ≤ b.energy →
      (∀ i, 0 ≤ τ i ∧ τ i ≤ ν i ∧ ν i ≤ R) →
      (∀ i, lag i ≤ D.lo * (ν i - τ i)) →
      gridTap I (v.resPrime.val^b.n) Y δ ≤ A →
      (∀ j i, ν j ≤ δ (.inl (a i))) →
      (∀ j i, o i < o j → ν j ≤ δ (.inr i)) →
      D.hi ≤ v.resPrime.val * D.lo →
      (∀ i j, 2*marks v r X t (V i) j ≤ b.n) →
      (∀ i j, 2*marks v r X t (U i) j ≤ b.n) →
      (∀ i, chargeAt hζ X (V i) v r t ≤ D.lo * R) →
      (∀ i, 0 ≤ δ (.inr (.inr i)) ∧ δ (.inr (.inr i)) ≤ τ (.inr i)) →
      (∀ i, chargeAt hζ X (U i) v r t ≤ D.lo * (τ (.inr i) - δ (.inr (.inr i)))) →
      (∀ i j, marks v r X t (V i) j * (natDepth v.resPrime s /
        (v.resPrime.val:ℝ)^j.1.val) ≤ D.lo * (H-R)) →
      (∀ j ≤ r, D.hi * R ≤ e * threshold v.resPrime j) →
      (∀ i j, e*marks v r X t (V i) j ≤ l) → ∀ hd : l ≤ b.n,
      ∃ Q : BProbe L I (fun _ => (γ ⊕ Fin (n+1) ⊕ Whole m k) → ModO E (v.resPrime.val ^ l)),
        Q.Ceil R ∧
        Q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hd)) ≤
          (actualRegister v T I V r X t (sources v (b:=b) a (Fin (n+1) ⊕ Whole m k)) D H).pull
            (scaleTuple s) ∧
        Q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hd)) ≤ A ∧
        returnMass r d D (τ ∘ Sum.inl) - (lowMain v T I (γ:=γ) r d g z D τ).defect A +
          D.width*(excess hζ V U X v r t - C + D.lo * scalarMass v U r X t (fun i => δ (.inr (.inr i)))) ≤ Q.cap := by
  obtain ⟨N,lag,h⟩ := h
  refine ⟨N,lag,?_⟩
  intro ι u L b P T I D R H τ ν δ A s e l hs hr hn hR hH hb hτ hl hA hi ho hD hj hk hc hδ hc' hg' he he' hd
  have h₁ (i) : D.hi * τ i ≤ b.energy :=
    (mul_le_mul_of_nonneg_left (((hτ i).2.1.trans (hτ i).2.2).trans hH) D.hi_pos.le).trans hb
  have h₂ := h T I D R τ ν δ A hr hn hR
    ((mul_le_mul_of_nonneg_left hH D.hi_pos.le).trans hb) hτ hl hA hi ho
  let J := lowMain v T I (γ:=γ) r d g z D τ
  let O := lowAux v T I (γ:=γ) U r X t D τ
  obtain ⟨Q,hQ,h₃,h₄,h₅⟩ := rescue hζ hm hg hu v T I V r X t
    (sources v (b:=b) a (Fin (n+1) ⊕ Whole m k)) (plan v U r X t d) s hs hR hH hr hD
    (sources_onto v ha) hj hb hc hg' he he' hd A (O ⊔ J) τ C hmass h₂
  refine ⟨Q,hQ,h₃,h₄,?_⟩
  have hx (i : Whole m k) : readsAt I A (δ (.inr (.inr i))) (auxForm v (b:=b) γ n i) := by
    have he := reads_row (L:=L) I (v.resPrime.val^b.n) univ (pureMatrix Y) δ
      (mem_univ (.inr (.inr i))) le_rfl
    rw [grid_identity] at he
    exact he.trans hA
  exact (net_bonus hζ hm hg hu v T I V U r X t (auxForm v (b:=b) γ n) D τ d hr hk
    (fun i => h₁ _) (fun i => δ (.inr (.inr i))) hδ hc' A J C hx).trans h₅
end
end Erdos137.Price
#print axioms Erdos137.Price.shared_bonus_probe

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open Erdos364.Relative Scalar Erdos137.Scalar.Frame Erdos137.Relative
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ E] [IsGalois F E] (hF : Module.finrank ℚ F = 2)
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Algebra K E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Jets.Frame L P b) (I : Sector)
  {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
  {m : α → ℕ} {k n : ℕ}
  (V U : Whole m k → Actual E) (r : ℕ) (X t : ℝ)
  (d : Branch E r → Fin (n+1) → ℕ) (f : Flag F) {χ : ℂ_[v.resPrime]} {ω : ℝ}
  (hω : 0 ≤ ω) (hχ : ‖χ‖ = Real.exp (-ω))
  (z : Fin 2 → 𝓞 E)
  (Y : γ → Fin (n+1) ⊕ Whole m k → 𝓞 E) (a : Whole m k → γ)
  (o : Fin (n+1) ⊕ Whole m k → ℕ) (C : ℝ)

def SharedBonus (P : Prism v.resPrime E) (ω gain : ℝ) : Prop :=
    ∃ (N : ℕ) (lag : Fin (n+1) ⊕ Whole m k → ℝ) (w : ℝ), 0 ≤ w ∧ ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} {b : Budget v.resPrime}
      (T : Jets.Frame L P b) (I : Sector) (D : Band) (R H : ℝ)
      (τ ν : Fin (n+1) ⊕ Whole m k → ℝ) (δ : γ ⊕ Fin (n+1) ⊕ Whole m k → ℝ)
      (A : BProbe L I (fun _ => (γ ⊕ Fin (n+1) ⊕ Whole m k) → b.alphabet E))
      (x : P.R) (u₀ : Fin (n+1) → ℝ) (s e l : ℕ), s ≠ 0 →
      r ≤ b.shifts → 2*N ≤ b.n → 0 ≤ R → R ≤ H → D.hi * H ≤ b.energy →
      (∀ i, 0 ≤ τ i ∧ τ i ≤ ν i ∧ ν i ≤ R) →
      (∀ i, lag i ≤ D.lo * (ν i - τ i)) →
      (∀ i, τ (.inl i) = τ (.inl 0)) → P.isTeich x → x ≠ 0 →
      w + P.w (0,emb v 1) x ≤ D.lo * τ (.inl 0) →
      (∀ i, P.w (0,emb v 1) x + i.val*ω ≤ D.lo * u₀ i) →
      (∀ i, 0 ≤ u₀ i ∧ u₀ i ≤ τ (.inl 0)) →
      tapRows I (v.resPrime.val^b.n) univ (flagGrid E γ m k n f) u₀ ≤ A →
      gridTap I (v.resPrime.val^b.n) Y δ ≤ A →
      (∀ j i, ν j ≤ δ (.inl (a i))) →
      (∀ j i, o i < o j → ν j ≤ δ (.inr i)) →
      D.hi ≤ v.resPrime.val * D.lo →
      (∀ i j, 2*marks v r X t (V i) j ≤ b.n) →
      (∀ i j, 2*marks v r X t (U i) j ≤ b.n) →
      (∀ i, chargeAt hζ X (V i) v r t ≤ D.lo * R) →
      (∀ i, 0 ≤ δ (.inr (.inr i)) ∧ δ (.inr (.inr i)) ≤ τ (.inr i)) →
      (∀ i, chargeAt hζ X (U i) v r t ≤ D.lo * (τ (.inr i) - δ (.inr (.inr i)))) →
      (∀ i j, marks v r X t (V i) j * (natDepth v.resPrime s /
        (v.resPrime.val:ℝ)^j.1.val) ≤ D.lo * (H-R)) →
      (∀ j ≤ r, D.hi * R ≤ e * threshold v.resPrime j) →
      (∀ i j, e*marks v r X t (V i) j ≤ l) → ∀ hd : l ≤ b.n,
      ∃ Q : BProbe L I (fun _ => (γ ⊕ Fin (n+1) ⊕ Whole m k) → ModO E (v.resPrime.val ^ l)),
        Q.Ceil R ∧
        Q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hd)) ≤
          (actualRegister v T I V r X t (sources v (b:=b) a (Fin (n+1) ⊕ Whole m k)) D H).pull
            (scaleTuple s) ∧
        Q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hd)) ≤ A ∧

        D.width*(gain + D.lo * scalarMass v U r X t (fun i => δ (.inr (.inr i))) +
          (depthSum d:ℝ)*(P.w (0,emb v 1) x + n/2*ω)) ≤ Q.cap

set_option maxHeartbeats 1500000 in
include hm hg hu hω hχ in
theorem shared_flag_bonus (ha : Function.Injective a)
    (h : SharedLow v V U r X t d (flagConj hF) z Y a o (C + clearCost v r (plan v U r X t d)
      (fun l => rowDen (flagConj hF l) z)))
    (q : ℝ) (hprice : DeckCharge (realSlot v) (flagSym hF v P z f χ n) 0 d
      (q + principalFee d (markFee v P (flagConj hF) z n) + (depthSum d:ℝ)*((n:ℝ)/2*ω)))
    (hmass : ∀ j, (∑ i, (marks v r X t (V i) j:ℝ)) = ∑ i, (plan v U r X t d j i:ℝ)) :
    SharedBonus hζ v V U r X t d f Y a o P ω (q + excess hζ V U X v r t - C) := by
  obtain ⟨N,lag,h₀⟩ := shared_bonus_probe hζ hm hg hu v V U r X t d (flagConj hF) z Y a o _ ha h hmass
  obtain ⟨w,j,hw,hw'⟩ := flag_main (γ:=γ) hF v P hω hχ z f d q U X t hprice
  refine ⟨max N j,lag,w,hw,?_⟩
  intro ι u L b T I D R H τ ν δ A x u₀ s e l hs hr hn hR hH hb hτ hl ht htx hx hc₀ hfx hfu hft hA hi ho hD hj hk hc hδ hc' hg' he he' hd
  obtain ⟨Q,hQ,h₁,h₂,h₃⟩ := h₀ T I D R H τ ν δ A s e l hs hr
    (by have := le_max_left N j;omega) hR hH hb hτ hl hA hi ho hD hj hk hc hδ hc' hg' he he' hd
  have h₄ := hw' T I τ A x u₀ hr (by have := le_max_right N j;omega) (hτ _).1
    ((mul_le_mul_of_nonneg_left (((hτ _).2.1.trans (hτ _).2.2).trans hH) D.hi_pos.le).trans hb)
    ht htx hx hc₀ hfx hfu hft
  refine ⟨Q,hQ,h₁,h₂,?_⟩
  linarith only [h₃,h₄]

variable {r t z f} {b₀ : 𝓞 F} (hf : f.Fits b₀ v (fun i => (z i:E)))
  {D : LocalPair F E v.resPrime}

set_option maxHeartbeats 1500000 in
include hm hg hu hf in
theorem shared_warm_bonus (hb₀ : b₀^2 = 3) (hr : 3 ≤ r) {N Z : ℕ} (hZ : 9 ≤ (Z:ℝ))
    {ε : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hε : 0 < ε) {q : E}
    (hz : (z 0:E) ≠ 0) (hq : (z 1:E) = (z 0:E)*q) (S : Selected v D z f)
    (Y : γ → Fin (2*N+1) ⊕ Whole m k → 𝓞 E)
    (o : Fin (2*N+1) ⊕ Whole m k → ℕ) (ha : Function.Injective a)
    (h : SharedLow v V U r X t (principalOrder hF v N Z ht ht') (flagConj hF) z Y a o
      (C + clearCost v r (plan v U r X t (principalOrder hF v N Z ht ht'))
        (fun l => rowDen (flagConj hF l) z)))
    (hmass : ∀ j, (∑ i, (marks v r X t (V i) j:ℝ)) =
      ∑ i, (plan v U r X t (principalOrder hF v N Z ht ht') j i:ℝ)) :
    let n := 2*N
    ∃ ω : ℝ, f.w/t < ω ∧ ω < f.w/t+ε ∧
      SharedBonus hζ v V U r X t (principalOrder hF v N Z ht ht') f Y a o D.Q ω
        (S.realRate hζ V U Z X n r t + index n * Module.finrank F E * rowRate v q t - C - ε) := by
  intro n
  letI : LinearOrder (FirstFiber F v) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  obtain ⟨ω,ξ,hω,hω',hξ,hc⟩ := flag_realized hF hr hf hz hq hb₀ S N Z hZ ht ht' hε
  let q₀ := S.rate n t (f.w/t) + ((n:ℝ)+1)*meanContact v Z n t D.Q r +
      index n * Module.finrank F E * rowRate v q t - ε
  have hw := (div_nonneg f.w_nonneg ht.le).trans hω.le
  refine ⟨ω,hω,hω',?_⟩
  have he : S.realRate hζ V U Z X n r t + index n * Module.finrank F E * rowRate v q t - C - ε =
      q₀ + excess hζ V U X v r t - C := by unfold Selected.realRate q₀;ring
  rw [he]
  exact shared_flag_bonus hF hζ hm hg hu v V U r X t (principalOrder hF v N Z ht ht') f hw hξ
    z Y a o C ha h q₀ hc hmass

end
end Erdos137.Price
#print axioms Erdos137.Price.shared_warm_bonus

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

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Algebra K E]
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hgood : Up.good K M)

set_option maxHeartbeats 1500000 in
include d hw ht hg hgood in
theorem shared_actual_bonus (l : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₀ ≤ 1)
    (z : Fin 2 → 𝓞 E) {a : E} (hz : (z 0:E) ≠ 0) (ha : (z 1:E) = (z 0:E)*a)
    (hA : ∀ x, A x = Up.markMatrix a x) (w₀ : FinPlace E) (D : ℕ)
    (hD : 3 ≤ D) {D₀ : LocalPair F E w₀.resPrime} {b : 𝓞 F} {f : Erdos364.Relative.Flag F}
    (hb : b^2 = 3) (hfit : f.Fits b w₀ (fun i => (z i:E))) (S : Selected w₀ D₀ z f)
    (hX : 9 ≤ (X:ℝ)) {ε : ℝ} (hε : 0 < ε)
    (c : Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k → ℕ)
    (G : γ → Coordinates (2*(r*q)) (Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k) → 𝓞 E)
    (e : Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k → γ)
    (he : Function.Injective e) (hc : ∀ i, ((c i:𝓞 E):E) ≠ 0)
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
    let gain := S.realRate hζ V U X t n D t₀ +
      index n * finrank F E * rowRate w₀ a t₀ - scaledDetRate (hu:=hu) P l act V c w₀ D t t₀
    ∃ ω : ℝ, f.w/t₀ < ω ∧ ω < f.w/t₀+ε ∧
      SharedBonus hζ w₀ V U D t t₀ M₀ f G e (fun i => o (part i)) D₀.Q ω (gain - ε) := by
  intro C act n V U m L o θ M₀ gain
  obtain ⟨hmass,h⟩ := shared_actual_low (hu:=hu) d hw ht P l ht₀ ht₁ z hz ha hA w₀ D c G e hc hG
  exact shared_warm_bonus hF hζ hm hg hgood w₀ V U t e
    (scaledDetRate (hu:=hu) P l act V c w₀ D t t₀) hfit hb hD hX ht₀ ht₁ hε hz ha S G
      (fun i => o (part i)) he h hmass

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.shared_actual_bonus
