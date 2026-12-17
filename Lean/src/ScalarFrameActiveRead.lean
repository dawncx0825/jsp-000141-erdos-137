import ScalarFrameMarkers

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice ProbeCalculus Cone Filter NumberField Finset Erdos137.Up Erdos137.Relative.Joint
open Erdos137.Price
open scoped Classical BigOperators
noncomputable section
variable {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  {v : FinPlace E} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {a H : ℝ} {p : Padding}

theorem PaddedRead.emits [L.WindowLaws] {I : Sector} {B D : Band} {g : Gal(E/ℚ)}
    {u : W.Val (fun _ => 𝓞 E)}
    (h : PaddedRead L W I p B g H u) (ha : a ≤ H)
    (hd : p.z * B.lo ≤ D.lo ∧ D.hi ≤ B.hi / p.z) :
    Emits L W g⁻¹ I D 1 a u := by
  apply Emits.leaf
  rw [inv_inv]
  let F : Finset Band := {p.left B,B,p.right B}
  refine ScaledModel.RealizesProfile.of_cover (s:=F) (f:=fun b => b.up 0 H)
    (fun i hi => h i (by simpa [F] using hi)) (fun i _ => (i.window_up ..).toRadial)
    (D.window_up ..).toRadial ?_
  intro r _
  by_cases hr : r ∈ D
  · have hh := (p.coverage B r).mpr ⟨hd.1.trans hr.1,hr.2.trans_le hd.2⟩
    obtain ⟨j,hj,hr'⟩ : ∃ j ∈ F, r ∈ j := by
      rcases hh with hl | hm | hr
      · exact ⟨p.left B,by simp [F],hl⟩
      · exact ⟨B,by simp [F],hm⟩
      exact ⟨p.right B,by simp [F],hr⟩
    exact ⟨j,hj,by rw [D.up_of_mem _ _ hr,j.up_of_mem _ _ hr']; exact max_le_max le_rfl ha⟩
  refine ⟨B,by simp [F],?_⟩
  rw [D.up_of_notMem _ _ hr]
  by_cases hh : r ∈ B
  · rw [B.up_of_mem _ _ hh]; exact le_max_left .. 
  rw [B.up_of_notMem _ _ hh]

attribute [local instance] Erdos137.Relative.Reading.finite Erdos137.Relative.Reading.nonempty
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable [IsGalois ℚ E] [IsTotallyComplex E]
  {M N Z G : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  {I : Type} [Fintype I] (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t N Z (V i) (fee i)) (A : Arrangement hζ V U fee D)
  (B : Signals I E N Z G) (cmd : B.Commands)

theorem active_read (L : ScaledModel v B.κ) (W : World L.series) (x : W.Val (fun _ => B.S))
    (hx : W.Sees ((((B.read hζ V U fee D A cmd).neutral).scale a).read L) x)
    (j : B.J) (i : I) (l : Parts N Z) (r : Fin (Calendar.batch G))
    (g : Gal(E/ℚ)) (u : ↥A.m.s) (hm : u ∈ A.m.active ((D i).V l) g) :
    let C := B.C (j,i,l)
    PaddedRead L W (C.I r) (Calendar.pad G) ((A.m.band u).scale (portion l * B.κ)
      (mul_pos (portion_pos l) B.hk)) g (a*B.H) (fun k w => C.signal r (x k w)) := by
  intro C
  let P := Up.live A.m (cells (J:=B.J) hζ V fee D)
  let id : {y // P y} := ⟨(j,i,l),⟨⟨g,⟨u,hm⟩⟩⟩⟩
  let k : A.m.Marked ((D i).V l) := ⟨g,⟨u,hm⟩⟩
  let b := A.m.listMap ((D i).V l)
  let batches := groups A.m (cells (J:=B.J) hζ V fee D) Up.factor B.C B.H Up.factor_pos B.hk
    (Calendar.batch_pos G) (Y:=fun y => B.Y y.1 y.2.1 y.2.2) (fun y => B.nonneg _ _ _)
  change W.Sees (((((catalog P batches (Calendar.pad G) cmd.rest).test + cmd.base)).scale a).read L) x at hx
  rw [map_add,Test.read_add,World.sees_sup] at hx
  have hh := catalog_read P batches cmd.rest id hx.1
  have he := batch_read (batches id) r (b.symm k) hh
  let h : 0 < portion l * B.κ := mul_pos (portion_pos l) B.hk
  change PaddedRead L W (C.I r) (Calendar.pad G) ((A.m.band (b (b.symm k)).2.val).scale _ h)
    (b (b.symm k)).1 (a * B.H) (fun k w => C.signal r (x k w)) at he
  rw [b.apply_symm_apply] at he
  exact he

end
end Erdos137.Scalar.Frame.Cold
