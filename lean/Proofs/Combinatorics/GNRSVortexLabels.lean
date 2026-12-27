import Proofs.Combinatorics.GNRSVortexData

/-!
# Joining the connected fibers of distinct base components

A vertex belongs to one component and gets its label there. The
componentwise terminal names live in different subtypes, so first
pass to names in the full terminal set. Each fiber then lifts with
the very same vertices and edges. This supplies the base minor and
the adjacency inclusion for the metric argument of `lem:sphere`.
-/

noncomputable section
namespace GNRS.Vortex
open SimpleGraph Problem Steiner

variable {V W : Type*} {F G : SimpleGraph V} {Z : Set V} {l : V → V → ℝ}
  {B : ℝ}

/-- Assemble functions from the distinct components into a single
function. Used both for terminal labels and for scalar potentials. -/
def patch (F : SimpleGraph V) (u : ∀ C : F.ConnectedComponent, C.supp → W) (v : V) : W :=
  u (F.connectedComponentMk v) ⟨v, rfl⟩

lemma patch_at (u : ∀ C : F.ConnectedComponent, C.supp → W) (C : F.ConnectedComponent)
    (x : C.supp) : patch F u x = u C x := by
  obtain ⟨x, hx⟩ := x
  change F.connectedComponentMk x = C at hx
  subst C
  rfl

/-- One assignment for each component, with its own terminal type. -/
abbrev Labels (F : SimpleGraph V) (Z : Set V) :=
  ∀ C : F.ConnectedComponent, C.supp → terminals Z C

/-- The global names are vertices of the vortex region. -/
def label (q : Labels F Z) : V → Z := patch F (fun C x => name (q C x))

lemma label_at (q : Labels F Z) (C : F.ConnectedComponent) (x : C.supp) :
    label q x = name (q C x) := patch_at (fun C x => name (q C x)) C x

/-- Vertex, edge and stretch guarantees for each independent
contraction, all with the same stretch constant. -/
def OnComponents (l : V → V → ℝ) (B : ℝ) (q : Labels F Z) : Prop :=
  ∀ C, Contracts (F.induce C.supp) (fun x y : C.supp => l x y) (terminals Z C) B (q C)

namespace OnComponents

variable {q : Labels F Z} (H : OnComponents l B q)

include H

lemma fixes (z : Z) : label q z = z := by
  let C := F.connectedComponentMk z
  let a : terminals Z C := ⟨⟨z, rfl⟩, z.property⟩
  change name (q C a.val) = name a
  rw [(H C).fixes a]

/-- A path through a single component fiber maps directly to a path
in the base. The global label stays equal to the specified terminal. -/
lemma path (C : F.ConnectedComponent) (x : C.supp) :
    ∃ p : F.Walk x (name (q C x)), ∀ v ∈ p.support, label q v = name (q C x) := by
  let S := {v : C.supp | q C v = q C x}
  let e : (F.induce C.supp).induce S →g F :=
    ⟨fun v => v.val.val, fun {_ _} adj => adj⟩
  obtain ⟨p⟩ := (H C).fibers (q C x) ⟨x, rfl⟩ ⟨(q C x).val, (H C).fixes (q C x)⟩
  refine ⟨p.map e, ?_⟩
  intro v hv
  erw [Walk.support_map] at hv
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv
  change label q z.val.val = _
  exact (label_at q C z.val).trans (congrArg name z.property)

/-- All fibers of the base are connected, and each contains its
own named terminal. -/
theorem labeled : Labeled F Z ∅ (label q) := by
  refine ⟨fun z => ⟨Set.notMem_empty _, H.fixes z⟩, fun x _ => ?_⟩
  obtain ⟨p, hp⟩ := H.path (F.connectedComponentMk x) ⟨x, rfl⟩
  exact ⟨p, fun z hz => ⟨Set.notMem_empty _, hp z hz⟩⟩

theorem minor : Minor (quotient F (label q)) F := H.labeled.minor

end OnComponents

/-- Every edge of a component quotient survives in the graph with
the old vortex edges reinstalled. -/
lemma Base.adj (D : Base G Z F) (q : Labels F Z) (C : F.ConnectedComponent)
    {x y : terminals Z C} (e : (quotient (F.induce C.supp) (q C)).Adj x y) :
    (quotient G (label q)).Adj (name x) (name y) := by
  obtain ⟨hne, u, v, hu, hv, he⟩ := e
  exact ⟨(name_injective C Z).ne hne, u.val, v.val, (label_at q C u).trans (congrArg name hu),
    (label_at q C v).trans (congrArg name hv), D.sub he⟩

#print axioms patch_at
#print axioms label_at
#print axioms OnComponents.fixes
#print axioms OnComponents.path
#print axioms OnComponents.labeled
#print axioms OnComponents.minor
#print axioms Base.adj

end GNRS.Vortex
