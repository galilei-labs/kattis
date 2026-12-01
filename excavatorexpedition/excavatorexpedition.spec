(** * Excavator Expedition *)

(** ** Description *)

(** Travel along directed roads from the first location to the last,
    maximizing happiness. Visiting an internal construction site (X) adds
    one; visiting a boring site (.) subtracts one. The first and last
    locations are homes and contribute zero. Roads form an acyclic graph.

    [@kattis excavatorexpedition]
    - Difficulty: 4.1
    - CPU time limit: 1 second
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Vertex count: $2 \le n \le 4 \times 10^{5}$; Edge count: $1 \le m \le 4 \times 10^{5}$.
    - The graph is acyclic and contains a path from the first vertex to the
      last. *)

(** ** Examples *)

(** - Input convention: Vertex and edge counts, a string of X/. vertex labels, then directed endpoint pairs.
    - Output convention: The maximum path score from vertex 0 to the last vertex. *)
(* Input:
13 15
.X...X.X...X.
0 1
0 2
1 3
2 4
3 5
4 5
5 6
5 7
5 8
6 12
7 9
8 10
9 11
10 11
11 12
Output:
2
*)

(** ** [@hide] Environment *)
(* @function        excavator
   @signature       PrimString.string -> array (uint * uint) -> sint
   @math_signature  String.string -> list (N * N) -> Z
   @summary         [excavator sites edges] takes the V
                    sites of a directed acyclic graph (sites.[i] = 'X' for a
                    construction site, '.' for a boring one) and its E edges
                    given as [(source, destination)] records, and returns the
                    largest happiness of a route from location 0 to location
                    V-1: the number of construction sites visited minus the
                    number of boring sites visited, the two ends not
                    counted. It may be negative.
                    It runs in at most $c_1(V+E+1)+c_2$ steps of the
                    cost model on a valid input, $V$ the number of sites and $E$
                    of passages (the topological sort and one relaxation
                    sweep), for two constants $c_1,c_2$.
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray
  Relations.
From Stdlib Require Import String Ascii.
From StdGalilei Require Import repr.
From KattisLib Require Import Cost.
Import ListNotations.
Open Scope Z_scope.

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).
(** The number of characters in [text]. *)
Definition slen (text : string) : N :=
  N.of_nat (String.length text).

(** A directed road in the input. *)
Definition edge (edges : list (N * N)) (origin destination : N) : Prop :=
  In (origin, destination) edges.

(** Every consecutive pair of locations is connected by a road. *)
Fixpoint walk (edges : list (N * N)) (locations : list N) : Prop :=
  match locations with
  | here :: ((next :: _) as rest) => edge edges here next /\ walk edges rest
  | _ => True
  end.

(** A walk from the first home to the last. *)
Definition route (sites : string) (edges : list (N * N)) (locations : list N) : Prop :=
  walk edges locations /\ hd_error locations = Some 0%N /\
  last locations 0%N = (slen sites - 1)%N.

(** The location has site marker [kind] in [sites]. *)
Definition is_site (sites : string) (kind : ascii)
  (location : N) : bool :=
  match String.get (N.to_nat location) sites with
  | Some found => Ascii.eqb found kind
  | None => false
  end.

(** The number of visits in [locations] with site marker [kind], excluding the two
    homes. *)
Definition count_sites (sites : string) (kind : ascii)
  (locations : list N) : Z :=
  Z.of_nat (List.length (filter (fun location =>
    andb (negb (orb (location =? 0)%N (location =? slen sites - 1)%N))
      (is_site sites kind location)) locations)).

(** The number of construction-site visits minus the number of boring-site visits
    along [locations], excluding the homes. *)
Definition happiness (sites : string)
  (locations : list N) : Z :=
  count_sites sites "X"%char locations - count_sites sites "."%char locations.

(** [@inside excavator_correct] Input bounds and acyclicity of the road network. *)
Record valid_input (sites : string) (edges : list (N * N)) : Prop := {
  vi_V : (2 <= slen sites <= 400000)%N;
  vi_E : (1 <= len edges <= 400000)%N;
  vi_edges : Forall (fun '(u,v) => (u < slen sites /\ v < slen sites)%N) edges;
  vi_sites : forall i, (0 < i < slen sites)%N ->
    is_site sites "."%char i = true \/ is_site sites "X"%char i = true;
  vi_homes : is_site sites "."%char 0 = true /\
    is_site sites "."%char (slen sites - 1) = true;
  vi_path : exists locations, route sites edges locations;
  vi_acyclic : forall location, ~ clos_trans N (edge edges) location location;
}.

(** ** Correctness *)

(** [@requirement] The output is the maximum happiness of a route between the two homes. *)
Definition excavator_spec (sites : string) (edges : list (N * N)) (output : Z) : Prop :=
  (exists locations, route sites edges locations /\ happiness sites locations = output) /\
  forall locations, route sites edges locations -> happiness sites locations <= output.

(** ** Complexity *)

(** [@requirement] Runs in $O(n+m+1)$ steps, where $n$ is the number of sites and $m$ the number of edges. *)
Definition excavator_time_spec (c1 c2 n_sites n_edges steps : nat) : Prop :=
  (steps <= c1 * (n_sites + n_edges + 1) + c2)%nat.

(** ** Interface *)

(** Find a route of maximum happiness from the first home to the last home
    through the acyclic road network, scoring internal construction sites
    positively and boring sites negatively.
    - Input [sites]: One marker per zero-based location: X is a construction site (+1), . a boring site (-1). Locations zero and [slen sites - 1] are homes and score zero despite their . markers.
    - Input [edges]: Directed road records [(source, destination)], both
      zero-based location indices.
    - Output [output]: Maximum route happiness, counting only internal locations. *)
Program excavator : PrimString.string -> array (uint * uint) -> sint.

(** [@example excavator]
    - Sample: 1
    - Input [sites]: ".X...X.X...X."%string
    - Input [edges]: [(0,1); (0,2); (1,3); (2,4); (3,5); (4,5); (5,6); (5,7); (5,8); (6,12); (7,9); (8,10); (9,11); (10,11); (11,12)]%N
    - Output [output]: 2%Z
*)

(** ** Bridge *)

(** [@requirement excavator_spec] [@fold full correctness statement] On
    valid represented inputs, [excavator] returns a represented
    output satisfying [excavator_spec]. *)
Specification excavator_correct :
  forall (sites : string) (edges : list (N * N))
         (sites_str : PrimString.string) (edges_arr : array (uint * uint)),
  valid_input sites edges -> repr sites_str sites ->
  repr edges_arr edges ->
  exists output : Z,
    repr (excavator sites_str edges_arr) output /\ excavator_spec sites edges output.

(** ** Complexity *)

(** [@hide] [excavator_cost] is the cost translation of [excavator] (the judge
    recomputes it and compares) ... *)
Complexity excavator_cost for excavator.

(** [@fold complexity bound] ... and runs in at most $c_1(V+E+1)+c_2$
    cost-model steps, where $V$ is the number of sites and $E$ is the number of
    passages (the topological sort and one relaxation sweep), for two constants
    quantified before the inputs, on every valid input. [@requirement excavator_time_spec] *)
Specification excavator_time : exists c1 c2 : nat,
  forall (sites : string) (edges : list (N * N))
         (sites_str : PrimString.string)
         (edges_arr : array (uint * uint)),
  valid_input sites edges -> repr sites_str sites -> repr edges_arr edges ->
  excavator_time_spec c1 c2 (size sites_str) (size edges_arr) (cost2 excavator_cost sites_str edges_arr).

(** [@hide] The kernel primitives (int, array, float, string) and their
    axioms. *)
Allowed Primitive Axioms.
