(** * Bilateral Projects *)

(** ** Description *)

(** Each project pairs an employee in Stockholm with one in London. Invite
    the fewest employees so every project has at least one member invited.
    Among minimum-size invitations, prefer one including employee 1009
    whenever possible. In graph terms, this is a minimum vertex cover of
    the bipartite graph of employees and projects.

    [@kattis bilateral]
    - Difficulty: 5.6
    - CPU time limit: 1 second
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Distinct project count: $1 \le m \le 10^{4}$.
    - Stockholm employee IDs: $10^{3} \le s_i \le 2 \times 10^{3} - 1$; London employee IDs: $2 \times 10^{3} \le l_i \le 3 \times 10^{3} - 1$. *)

(** ** Examples *)

(** - Input convention: Project count, followed by the Stockholm and London employee IDs for each project.
    - Output convention: Minimum invitation size, followed by one invited employee ID per line. *)
(* Input:
2
1009 2011
1017 2011
Output:
1
2011
*)

(** ** [@hide] Environment *)

(* @function        bilateral
   @signature       array (uint * uint) -> array uint
   @math_signature  list (N * N) -> list N
   @summary         [bilateral projects] takes [(stockholm, london)] project pairs,
                    each with one Stockholm employee and one London employee.
                    It returns the employee IDs of a smallest invitation
                    containing at least one member of each project. Among
                    minimum-size invitations, it includes the friend, employee
                    $1009$, whenever such an invitation exists.
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray.
From StdGalilei Require Import repr.
Import ListNotations.
Open Scope N_scope.

(* Project teams are pairs of employee IDs. *)

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** The employee to include in a minimum-size invitation whenever possible: 1009. *)
Definition friend : N := 1009.

(** [invitees] lists distinct employees and includes a member of each project. *)
Definition invitation (projects : list (N * N)) (invitees : list N) : Prop :=
  NoDup invitees /\
  Forall (fun '(stockholm, london) => In stockholm invitees \/ In london invitees) projects.

(** A minimum-size invitation covering all projects. *)
Definition smallest (projects : list (N * N)) (invitees : list N) : Prop :=
  invitation projects invitees /\
  forall other, invitation projects other -> len invitees <= len other.

(** [@inside bilateral_correct] Project count, employee ID ranges, and unique pairs. *)
Record valid_input (projects : list (N * N)) : Prop := {
  vi_m : 1 <= len projects <= 10000;
  vi_employees : Forall (fun '(stockholm, london) =>
    1000 <= stockholm <= 1999 /\ 2000 <= london <= 2999) projects;
  (* The same Stockholm–London employee pair cannot occur in two projects. *)
  vi_distinct : NoDup projects;
}.

(** ** Correctness *)

(** [@requirement] Invite the fewest employees and include employee 1009 whenever
    a minimum-size invitation can do so. *)
Definition bilateral_spec (projects : list (N * N)) (output : list N) : Prop :=
  smallest projects output /\
  ((exists other, smallest projects other /\ In friend other) -> In friend output).

(** ** Interface *)

(** Invite the fewest employees so each project has an invited team member,
    preferring a minimum-size invitation that includes employee 1009.
    - Input [projects]: [(stockholm_employee, london_employee)] pairs.
    - Output [output]: Distinct invited employee IDs, covering every project with the fewest invitees and including employee 1009 whenever possible at that size. *)
Program bilateral : array (uint * uint) -> array uint.

(** [@example bilateral]
    - Sample: 1
    - Input [projects]: [(1009,2011); (1017,2011)]%N
    - Output [output]: [2011]
*)

(** ** Bridge *)

(** [@requirement bilateral_spec] [@fold full
    correctness statement] On valid represented inputs,
    the program returns a represented output satisfying
    [bilateral_spec]. *)
Specification bilateral_correct :
  forall (projects : list (N * N)) (rows : array (uint * uint)),
  valid_input projects -> repr rows projects ->
  exists output : list N, repr (bilateral rows) output /\ bilateral_spec projects output.

(** [@hide] The kernel primitives (int, array, float,
    string) and their axioms. *)
Allowed Primitive Axioms.
