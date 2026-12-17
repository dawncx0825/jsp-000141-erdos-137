import UpTower
import UpSelect
import UpOrdered

namespace Erdos137.Scalar.Frame
open Erdos137.Up Erdos137.Relative Erdos137.Shift.Band Sink
open Erdos364 Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith NumberField Finset Module Real Filter Topology
open scoped Classical MatrixOrder ComplexOrder
noncomputable section
variable {E I G : Type} [Field E] [NumberField E] [Fintype I] {X M Z r q w k : ℕ}
  {F : Family G E I X} {Y : ℝ} {h : I → (ZMod M)ˣ} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  {Q : ∀ i, Lines (F.J i) (orbit hm hf (h i)) Y Z} {t : ℝ}
  {u : E} (hu : u^2=3) (a : ℕ) (j : FinitePlace E → Fin 12)
  (P : Layout F Q r q w k t (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))

def onLayout (A : Sheet (Inputs F r (2*(r*q)) k)) (V : ℝ) :=
  ∀ᶠ l in atTop, orderedTest a u X (2*(r*q)) A.p A.f A.leaf V
    (total (hu:=hu) P l) (rows P l)

variable [IsTotallyComplex E] [Fintype G] {H U : G → ℝ} (B : ArchData F u H U)
include B in
theorem ready_layout (hZ : 32*(r*q) ≤ Z) (A : Sheet (Inputs F r (2*(r*q)) k)) (V : ℝ)
    (hr : let n := 2*(r*q)
          A.ranks = degree E*(n+1)*n*(Trace.profile X).R + ∑ i, (A.f i).R)
    (hh : onLayout hu a P A V) :
    let n := 2*(r*q)
    let e := degree E
    let T := Trace.profile X
    V + (∑ i, (A.f i).C) ≤ n*T.R*(e*(n+1)*n*T.B - e*gram n) +
      (∑ i, (A.f i).B*(A.f i).R/e) + e*(index n * chargeSum E a) +
      (∑ i, (A.p i).bill e (A.leaf i)) + (leadingRows X n H U + log (budget F r k n) * A.ranks) :=
  compare_ordered hu a P A.p A.f A.leaf V _ _ (total_limit (hu:=hu) P B hZ) hr hh

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.ready_layout

namespace Erdos137.Up
open NumberField Module Filter Erdos137.Scalar Erdos137.Scalar.Sink Erdos137.Relative
open Erdos137.Scalar.Sink.Cyclotomic Erdos137.Shift.Band
open Erdos364 Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section

theorem topRoot {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [Algebra F E] {r : 𝓞 F} (hr : r^2=3) : (algebraMap F E (r:F))^2 = 3 := by
  have h : (r:F)^2=3 := by
    change (algebraMap (𝓞 F) F r)^2=3
    rw [← map_pow,hr,map_ofNat]
  rw [← map_pow,h,map_ofNat]

theorem mark_nonzero {F E : Type} [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] (y : E) (x : Gal(E/F) × Bool) : (markMatrix y x).det ≠ 0 :=
  by rw [mark_det]; exact one_ne_zero

def GraphCase : Prop :=
  ∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois ℚ K] [IsTotallyComplex K] [IsTotallyReal F]
    [IsGalois F K] {r : 𝓞 F} (hr : r^2=3) (hF : finrank ℚ F = 2)
    (a : ℕ) (q : K) (i : FinitePlace K → Fin 12)
    (s : Finset (FinitePlace K)),
    (∀ v : FinitePlace K, v ∉ s → v q ≤ 1) →
    (∀ x : Fin 2 → K, x 0 ≠ 0 → x 1 = x 0*q →
      ∀ v, (mixedFlag a r hr q i v).Fits r v x) →
    StableBase F a q i →
    ∀ (X : ℕ), 9 ≤ X → ∀ (ε : ℝ), 0 < ε →
    ∀ (c : Choice K X ε) [NeZero c.M]
      {E : Type} [Field E] [NumberField E] [Algebra F E] [Algebra K E]
      [IsScalarTower F K E] [IsGalois ℚ E] [IsGalois F E] [IsTotallyComplex E]
      (ζ : E) (hζ : IsPrimitiveRoot ζ c.M), IntermediateField.adjoin K ({ζ} : Set E) = ⊤ →
    let u := algebraMap F E (r:F)
    let y := algebraMap K E q
    let U := ∑ v ∈ s, delta v 1 q / degree K
    let C := family hζ c.prime c.far hF X (markMatrix y) (mark_nonzero y)
    let act := fun j (b : C.J j) => baseEquiv hF ((C.slice j).label b)
    ∀ k b z Z w : ℕ, 0 < k → 0 < 2*(c.r*b) → 0 < z → Z+1=2^z →
      32*(c.r*b) ≤ Z → 2*Z ≤ k*w →
      ∀ p, ∀ Q : Boards hζ c.prime c.far hF X Z,
        BuiltDisplay hζ c.prime c.far hF X (markMatrix y) (mark_nonzero y) c.r b True p Q →
      ∀ t : ℝ, (X:ℝ) < t →
      let n := 2*(c.r*b)
      let S := sheet hζ c.prime c.far C (fun i => i.val) act Q c.r n w k t
        (smallLeaves (Bool × Cell X) Z)
      let d := (finrank F E:ℝ)
      let V := volumeTarget X n d (pivotSum E a) (contactSum E a)
        (OAI.NumberTheory.ABC.logRootDiscriminant E) U
      ∀ P : Frame.Layout (Z:=Z) (Y:=(X:ℝ)) (h:=fun i : Clusters hζ => i.val)
        (hm:=c.prime) (hf:=c.far) C Q c.r b w k t
        (Frame.mainMeter n u) (Frame.mainMeter_det (topRoot (E:=E) hr) n),
      Frame.onLayout (topRoot (E:=E) hr) a P S V

set_option maxHeartbeats 800000

theorem tower_of_graph (h : GraphCase) : TowerCase := by
  intro F K _ _ _ _ _ _ _ _ _ r hr hF a q i s hs hf stable X hX ε hε c _ E _ _ _ _ _ _ _ _ ζ hζ hg u y U H hH
  let C := family hζ c.prime c.far hF X (markMatrix y) (mark_nonzero y)
  let act := fun j (b : C.J j) => baseEquiv hF ((C.slice j).label b)
  let d := (finrank F E:ℝ)
  have hu : u^2 = 3 := topRoot (E:=E) hr
  let B : Frame.ArchData C u H (fun _ => U) := {
    L := marksLog u y
    det := fun v i j => mark_one y v ((C.slice i).label j)
    length := fun v i j => marked_length hu y v ((C.slice i).label j)
    mean := hH }
  obtain ⟨k,hk,hq⟩ := select_sheet c hζ hF hX (markMatrix y) (mark_nonzero y) hε hg
  obtain ⟨b,hb⟩ := hq.exists
  dsimp only at hb
  obtain ⟨hn,hv,z,Z,w,hz,hdz,hlz,hw,p,Q,hQ,ht⟩ := hb
  let n := 2*(c.r*b)
  obtain ⟨t,ht',hsel⟩ := ht.exists
  obtain ⟨hR,hS,herr⟩ := hsel
  let S := sheet hζ c.prime c.far C (fun i => i.val) act Q c.r n w k t
    (smallLeaves (Bool × Cell X) Z)
  obtain ⟨P⟩ := hQ.install w k t hw (Frame.mainMeter n u) (Frame.mainMeter_det hu n)
  have hh := h hr hF a q i s hs hf stable X hX ε hε c ζ hζ hg k b z Z w hk hn hz hdz hlz hw p Q hQ t ht' P
  have he : degree E = 2*d := by
    rw [degree,← finrank_mul_finrank ℚ F E,hF,Nat.cast_mul,Nat.cast_ofNat]
  have hrank : (∑ i, (S.p i).R) = degree E*(n+1)*n*(Trace.profile X).R + ∑ j, (S.f j).R := by
    rw [he]
    exact hR
  let D := OAI.NumberTheory.ABC.logRootDiscriminant E
  let V := volumeTarget X n d (pivotSum E a) (contactSum E a) D U
  have hp := Frame.ready_layout hu a P B hlz S V hrank hh
  try dsimp only at hp
  rw [he] at hp
  have hc : (Fintype.card Gal(E/F):ℝ) = d := by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  let L := leadingRows X n H (fun _ => U)
  exact ⟨n,hn,hv,frame_data (n:=n) hX d (pivotSum E a) (contactSum E a) D U (chargeSum E a)
    (edgeVolume F E) (3*ε) (L + Real.log (Frame.budget C c.r k n) * S.ranks)
    H S hc hS (herr L) hp⟩

theorem height_of_graph (h : GraphCase) : HeightInput := tower_height (tower_of_graph h)

end
end Erdos137.Up
#print axioms Erdos137.Up.tower_of_graph
#print axioms Erdos137.Up.height_of_graph




