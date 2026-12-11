# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Janssen’s lower bound for the annealed Potts critical parameter with Pareto weights

## Original statement

    For every pair of real parameters \(\tau\ge 5\) and \(q>2\), does the unique positive zero \(t_c\) of the Pareto criticality function \(K\) satisfy
    
    \[
    t_c>2\frac{\tau-5}{\tau-4}\log(q-1)\,?
    \]

## Source or original work

    A. J. E. M. Janssen states the conjecture in Section Six, page seventeen, Equation Eighty-five, of Analysis of quantities determining the critical inverse temperature in the annealed Potts model with Pareto vertex weights, third version.

## Definitions and assumptions

    The external field is zero. Let \(W\) be the vertex weight with density
    
    \[
    f_\tau(w)=(\tau-1)w^{-\tau}\mathbf{1}_{[1,\infty)}(w) \qquad (w\ge 0).
    \]
    
    For \(t\ge 0\), use expectations with respect to this law to define the order parameter and the criticality function.
    
    \[
    F_0(t)=\frac{\mathbb{E}\!\left[W\frac{e^{tW}-1}{e^{tW}+q-1}\right]}{\mathbb{E}[W]}.
    \]
    
    \[
    K(t)=\frac{\mathbb{E}\!\left[\log\!\left(\frac{e^{tW}+q-1}{q}\right)\right]}{\mathbb{E}[W]}-\frac{q-1}{2q}\,tF_0(t)-\frac{t}{q}.
    \]
    
    For these parameters, \(K\) has a unique positive zero.
