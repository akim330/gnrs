import Proofs.Combinatorics.GNRSVortexForest

/-!
# Ambient geodesics supplied by the perimeter forest

An oriented segment in the forest has cost equal to the change of
the nearest-terminal distance. This proves `Signed.Minimizes` for the
actual mapped walk on the ambient graph and also for the walk on the
base graph, which can be disconnected. The path from any vertex to
its root contains just one perimeter vertex.
-/

noncomputable section
namespace GNRS.Vortex.Forest
open SimpleGraph Problem

variable {V : Type*} {G F : SimpleGraph V} {Y T : Set V}
  {l : V → V → ℝ} (A : Forest G F Y T l) {x y : Y}

/-- Telescoping the distance changes is independent of the choice
between the base graph and the ambient graph. -/
lemma path_cost {K : SimpleGraph V} (g : A.tree.graph →g K)
    (hg : ∀ v : Y, g v = v) {p : A.tree.graph.Walk x y} (hp : A.tree.Follows p) :
    Signed.cost l (p.map g) = A.radius x - A.radius y := by
  induction p with
  | nil => exact (sub_self _).symm
  | @cons x y z e p ih =>
    obtain ⟨he, hp⟩ := (Descent.follows_cons e p).mp hp
    have ht := (A.edge x (fun h => e.ne (h.symm.trans he))).2
    rw [he] at ht
    rw [Walk.map_cons, Signed.cost_cons, ih hp, hg, hg]
    linarith only [ht]

variable [Fintype V]

/-- No ambient walk between the same endpoints is shorter, including
one passing through other vortices. -/
theorem ambient_min {p : A.tree.graph.Walk x y} (hp : A.tree.Follows p) :
    Signed.Minimizes l (p.map A.ambient) := by
  intro q
  rw [A.path_cost A.ambient (fun _ => rfl) hp]
  have h₁ := A.nearest.lip A.connected A.lengths x y
  have h₂ : distance G l x y ≤ Signed.cost l q := A.lengths.dist_le A.connected q
  linarith only [h₁, h₂]

/-- Oriented segments are also minimizing with respect to the base
alone. The ambient distance bounds any base walk from below. -/
theorem base_min {p : A.tree.graph.Walk x y} (hp : A.tree.Follows p) :
    Signed.Minimizes l (p.map A.base) := by
  intro q
  rw [A.path_cost A.base (fun _ => rfl) hp]
  have h₁ := A.nearest.lip A.connected A.lengths x y
  have h₂ : distance G l x y ≤ Signed.cost l q :=
    along_walk (A.lengths.dist_zero A.connected) (A.lengths.triangle A.connected)
      (fun _ _ e => A.lengths.dist_le_edge A.connected (A.sub e)) q
  linarith only [h₁, h₂]

/-- The canonical ambient route ends at the unique terminal of the
starting component. -/
def path (x : Y) : G.Walk x (A.tree.root x) := (A.tree.route x).map A.ambient

lemma path_min (x : Y) : Signed.Minimizes l (A.path x) :=
  A.ambient_min (A.tree.follows x)

lemma simple (x : Y) : (A.path x).IsPath :=
  (A.tree.follows x).isPath.map (f := A.ambient) Subtype.val_injective

/-- Distances to the chosen root agree in the ambient graph and in
the base. They also attain the minimum over all perimeter vertices. -/
theorem root_distance (x : Y) :
    distance G l x (A.tree.root x) = A.radius x ∧
    distance F l x (A.tree.root x) = A.radius x := by
  have hz := A.terminal_zero (A.root_mem x)
  have hp := A.tree.follows x
  exact ⟨(distance_eq (A.ambient_min hp)).trans
      ((A.path_cost A.ambient (fun _ => rfl) hp).trans (by rw [hz, sub_zero])),
    (distance_eq (A.base_min hp)).trans
      ((A.path_cost A.base (fun _ => rfl) hp).trans (by rw [hz, sub_zero]))⟩

/-- Exact correspondence of visits between the two vertex types. -/
lemma support (x : Y) (v : V) :
    v ∈ (A.path x).support ↔ ∃ z ∈ (A.tree.route x).support, (z : V) = v := by
  unfold path
  erw [Walk.support_map, List.mem_map]
  rfl

lemma inside_path (x : Y) {v : V} (hv : v ∈ (A.path x).support) : v ∈ Y := by
  obtain ⟨z, _, rfl⟩ := (A.support x v).mp hv
  exact z.property

/-- A perimeter vertex on a route is necessarily its final point. -/
theorem terminal_on_path (x : Y) {v : V} (hv : v ∈ (A.path x).support) (ht : v ∈ T) :
    v = (A.tree.root x : V) := by
  obtain ⟨z, hz, rfl⟩ := (A.support x v).mp hv
  exact congrArg Subtype.val ((A.tree.follows x).fixed_end hz ((A.stop z).mpr ht))

#print axioms path_cost
#print axioms ambient_min
#print axioms base_min
#print axioms path_min
#print axioms simple
#print axioms root_distance
#print axioms support
#print axioms inside_path
#print axioms terminal_on_path

end GNRS.Vortex.Forest
