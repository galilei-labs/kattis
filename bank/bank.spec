(** * Bank Queue *)

(** ** Description *)

(** A bank is about to close, and customers are waiting to deposit cash.
    Only one counter is open, serving one customer per minute. Each customer
    has a departure deadline: service must start no later than that minute.
    Choose which customers to serve, and in what order, to collect the most
    cash before closing. Each customer can be served at most once.

    [@kattis bank]
    - Difficulty: 2.3
    - CPU time limit: 1 second
    - Memory limit: 1024 MB

    **Kattis Bounds**
    - Job count: $1 \le n \le 10^{4}$; closing time: $1 \le T \le 47$.
    - Rewards: $1 \le c_i \le 10^{5}$; deadlines: $0 \le t_i < T$. *)

(** ** Examples *)

(** - Input convention: Job count and closing time, followed by reward-deadline pairs.
    - Output convention: A single integer giving the maximum total reward. *)
(* Input:
4 4
1000 1
2000 2
500 2
1200 0
Output:
4200
*)

(** ** [@hide] Environment *)

(* @function        bank
   @signature       uint -> array (uint * uint) -> uint
   @math_signature  N -> list (N * N) -> N
   @summary         [bank closing_time customers] is the largest
                    total cash the bank can collect in the closing_time
                    minutes before it closes, serving at most one person per
                    minute. Each customer is given as [(cash, deadline)];
                    service must start no later than that deadline.
*)

From Stdlib Require Import ZArith NArith List Uint63 PArray.
From StdGalilei Require Import repr.
Import ListNotations.
Open Scope N_scope.

(* Each customer line supplies that customer's [(cash, deadline)] pair. *)

(** ** Definitions *)

(** The number of elements of [l]. *)
Definition len {A} (l : list A) : N :=
  N.of_nat (List.length l).

(** A schedule lists, minute by minute from minute 0,
    the person served during that minute ([Some person])
    or an idle minute ([None]). *)
Definition schedule := list (option N).

(** The persons a schedule serves, in order. *)
Definition served (plan : schedule) : list N :=
  flat_map
    (fun slot => match slot with Some person => [person] | None => [] end)
    plan.

(** The customer at a zero-based queue index, with a default outside the queue. *)
Definition customer_at (customers : list (N * N)) (index : N) : N * N :=
  nth (N.to_nat index) customers (0, 0).

(** Finish before closing and serve each customer at most once, by their deadline. *)
Definition valid_schedule (closing_time : N)
  (customers : list (N * N)) (plan : schedule) : Prop :=
  len plan <= closing_time /\ NoDup (served plan) /\
  forall minute person, nth_error plan minute = Some (Some person) ->
    person < len customers /\ N.of_nat minute <= snd (customer_at customers person).

(** Sum the deposits of the customers identified by [people], using their
    zero-based indices into [customers]. *)
Fixpoint served_cash (customers : list (N * N)) (people : list N) : N :=
  match people with
  | [] => 0
  | person :: rest => fst (customer_at customers person) + served_cash customers rest
  end.

(** The cash collected from the customers served. *)
Definition value (customers : list (N * N)) (plan : schedule) : N :=
  served_cash customers (served plan).

(** [@inside bank_correct] Input constraints based on the Kattis problem bounds. *)
Record valid_input (closing_time : N) (customers : list (N * N)) : Prop := {
  vi_n : 1 <= len customers <= 10000;
  vi_t : 1 <= closing_time <= 47;
  vi_customers : Forall (fun '(cash, deadline) =>
    1 <= cash <= 100000 /\ deadline < closing_time) customers;
}.

(** ** Correctness *)

(** [@requirement] The output is the maximum cash collected by a valid schedule. *)
Definition bank_spec (closing_time : N) (customers : list (N * N)) (output : N) : Prop :=
  (exists plan, valid_schedule closing_time customers plan /\
    value customers plan = output) /\
  (forall plan, valid_schedule closing_time customers plan ->
    value customers plan <= output).

(** ** Interface *)

(** Serve at most one waiting customer per minute to maximize cash deposited
    before the bank closes, respecting each customer's departure deadline.
    - Input [closing_time]: Number of service minutes available, starting at minute zero.
    - Input [customers]: Cash amount and latest service start minute for each customer.
    - Output [output]: Maximum total cash collected from customers served before closing. *)
Program bank : uint -> array (uint * uint) -> uint.

(** [@example bank]
    - Sample: 1
    - Input [closing_time]: 4
    - Input [customers]: [(1000,1); (2000,2); (500,2); (1200,0)]%N
    - Output [output]: 4200
*)

(** ** Bridge *)

(** [@requirement bank_spec] [@fold full correctness
    statement] On valid represented inputs, the program
    returns a represented output satisfying [bank_spec]. *)
Specification bank_correct :
  forall (closing_time : N) (customers : list (N * N))
         (closing_time_int : uint) (customers_arr : array (uint * uint)),
  valid_input closing_time customers ->
  repr closing_time_int closing_time ->
  repr customers_arr customers ->
  exists output : N,
    repr (bank closing_time_int customers_arr) output /\
    bank_spec closing_time customers output.

(** [@hide] The kernel primitives (int, array, float,
    string) and their axioms. *)
Allowed Primitive Axioms.
