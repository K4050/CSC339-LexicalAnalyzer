class State:
    def __init__(self):
        self.transitions = {}

    def add_transition(self, char, state):
        if char not in self.transitions:
            self.transitions[char] = set()
        self.transitions[char].add(state)


class accept_State(State):
    """An accepting state that carries the matched token name and its priority
    (position in the specification list, smaller = higher priority)."""
    def __init__(self, token: str, priority: int = 0):
        super().__init__()
        self.token = token
        self.priority = priority


class NFA:
    def __init__(self, initial_State, accept_States, alphabet, states):
        self.alphabet = alphabet
        self.initial_State = initial_State
        self.accept_States = accept_States
        self.states = states

    def Transition(self, state, char):
        return state.transitions.get(char, set())


OPCHAR = {'|', '(', ')', '*', '+', '?', '@'}


def expand_class(regex, i):
    """regex[i] is '['. Returns (set of chars in the class, index just after ']')."""
    i += 1
    chars = set()
    while i < len(regex) and regex[i] != ']':
        lo = regex[i]
        if lo == '\\' and i + 1 < len(regex):
            lo = regex[i + 1]
            i += 1
        i += 1
        # range like a-z (a '-' right before ']' is a literal '-')
        if i + 1 < len(regex) and regex[i] == '-' and regex[i + 1] != ']':
            hi = regex[i + 1]
            i += 2
            if lo > hi:
                raise ValueError(f"bad range {lo}-{hi}")
            chars.update(chr(x) for x in range(ord(lo), ord(hi) + 1))
        else:
            chars.add(lo)
    if i >= len(regex):
        raise ValueError("missing ']'")
    if not chars:
        raise ValueError("empty character class []")
    return frozenset(chars), i + 1


def tokenize(regex):
    """Split the regex into tokens.
    Operands (a char, an escaped char, or a [class]) become frozensets of chars;
    operators stay as one-character strings."""
    tokens = []
    i = 0
    while i < len(regex):
        c = regex[i]
        if c == '[':
            chars, i = expand_class(regex, i)
            tokens.append(chars)
        elif c == '\\':
            if i + 1 >= len(regex):
                raise ValueError("dangling '\\' at end of regex")
            tokens.append(frozenset(regex[i + 1]))
            i += 2
        elif c in '|()*+?':
            tokens.append(c)
            i += 1
        else:
            tokens.append(frozenset(c))
            i += 1
    return tokens


def insertConcatSymbol(tokens):
    result = []
    for k, curr in enumerate(tokens):
        result.append(curr)
        # If there is a next token, check if '@' belongs between curr and it
        if k + 1 < len(tokens):
            nxt = tokens[k + 1]
            if curr not in ('|', '(') and nxt not in ('|', ')', '*', '+', '?'):
                result.append('@')
    return result


def regex_to_postfix(regex):
    operations_precedence = {'*': 3, '+': 3, '?': 3, '@': 2, '|': 1}
    tokens = insertConcatSymbol(tokenize(regex))
    result = []
    operators_stack = []

    for c in tokens:
        # Operand (char, escaped char or character class)
        if isinstance(c, frozenset):
            result.append(c)

        # Open parenthesis
        elif c == "(":
            operators_stack.append(c)

        # Close parenthesis
        elif c == ")":
            while operators_stack and operators_stack[-1] != "(":
                result.append(operators_stack.pop())
            if not operators_stack:
                raise ValueError(f"Invalid regex '{regex}': unbalanced ')'")
            operators_stack.pop()

        # Operator
        else:
            while (
                len(operators_stack) > 0
                and operators_stack[-1] != "("
                and operations_precedence[c] <= operations_precedence[operators_stack[-1]]
            ):
                result.append(operators_stack.pop())
            operators_stack.append(c)

    while operators_stack:
        op = operators_stack.pop()
        if op == "(":
            raise ValueError(f"Invalid regex '{regex}': missing ')'")
        result.append(op)

    return result


def demote(state):
    """Turn an accept_State into a plain State (it is no longer final)."""
    state.__class__ = State
    del state.token
    del state.priority


def simpleNFA(chars, token, priority):
    initial_state = State()
    accept_state = accept_State(token, priority)
    # One edge per char in the set, all to the same accept state (2 states total)
    for c in chars:
        initial_state.add_transition(c, accept_state)
    return NFA(initial_state, {accept_state}, set(chars), {initial_state, accept_state})


def concat_NFAs(NFA1: NFA, NFA2: NFA):
    initial_state = NFA1.initial_State
    accept_states = NFA2.accept_States

    nfa1_accept = NFA1.accept_States.pop()
    # Demote accept_State for NFA1
    demote(nfa1_accept)
    # Epsilon transition from acceptState of NFA1 to InitialState NFA2
    nfa1_accept.add_transition('Ɛ', NFA2.initial_State)

    return NFA(
        initial_state,
        accept_states,
        NFA1.alphabet.union(NFA2.alphabet),
        NFA1.states.union(NFA2.states),
    )


def union_NFAs(NFA1: NFA, NFA2: NFA):
    initial_state = State()

    nfa1_acceptstate = NFA1.accept_States.pop()
    nfa2_acceptstate = NFA2.accept_States.pop()

    # Create 1 accept state with the token
    accept_state = accept_State(nfa1_acceptstate.token, nfa1_acceptstate.priority)

    # Demote both accept states
    demote(nfa1_acceptstate)
    demote(nfa2_acceptstate)

    nfa1_acceptstate.add_transition('Ɛ', accept_state)
    nfa2_acceptstate.add_transition('Ɛ', accept_state)

    initial_state.add_transition('Ɛ', NFA1.initial_State)
    initial_state.add_transition('Ɛ', NFA2.initial_State)
    return NFA(
        initial_state,
        {accept_state},
        NFA1.alphabet.union(NFA2.alphabet),
        NFA1.states.union(NFA2.states).union({initial_state, accept_state}),
    )


def kleene_NFA(nfa: NFA):
    initial_state = State()
    old_acceptstate = nfa.accept_States.pop()
    new_accept_state = accept_State(old_acceptstate.token, old_acceptstate.priority)

    # Demote old accept state
    demote(old_acceptstate)

    initial_state.add_transition('Ɛ', nfa.initial_State)
    initial_state.add_transition('Ɛ', new_accept_state)
    new_accept_state.add_transition('Ɛ', initial_state)
    old_acceptstate.add_transition('Ɛ', new_accept_state)

    return NFA(
        initial_state,
        {new_accept_state},
        nfa.alphabet,
        nfa.states.union({initial_state, new_accept_state}),
    )


def closure_NFA(nfa: NFA):
    accept_state = nfa.accept_States.pop()
    accept_state.add_transition('Ɛ', nfa.initial_State)
    nfa.accept_States.add(accept_state)
    return nfa


def optionalNFA(nfa: NFA):
    # A fresh initial state is required: reusing nfa.initial_State is wrong when
    # a loop inside nfa leads back to it, e.g. (a+b)? would accept "a".
    initial_state = State()
    old_accept_state = nfa.accept_States.pop()
    new_accept_state = accept_State(old_accept_state.token, old_accept_state.priority)

    # Demote the old accept state to a plain State
    demote(old_accept_state)

    initial_state.add_transition('Ɛ', nfa.initial_State)
    initial_state.add_transition('Ɛ', new_accept_state)
    old_accept_state.add_transition('Ɛ', new_accept_state)

    return NFA(
        initial_state,
        {new_accept_state},
        nfa.alphabet,
        nfa.states.union({initial_state, new_accept_state}),
    )


def NFA_Builder(regex: str, token: str, priority: int = 0):
    postfix_tokens = regex_to_postfix(regex)
    nfa_stack: list[NFA] = []

    unary_ops = {
        "*": kleene_NFA,
        "+": closure_NFA,
        "?": optionalNFA,
    }
    binary_ops = {
        "@": concat_NFAs,
        "|": union_NFAs,
    }

    for item in postfix_tokens:
        # 1. Operand (char, escaped char or class) -> 2-state NFA
        if isinstance(item, frozenset):
            nfa_stack.append(simpleNFA(item, token, priority))

        # 2. Unary operator (*, +, ?) -> pops 1 NFA, wraps it, pushes back
        elif item in unary_ops:
            if not nfa_stack:
                raise ValueError(f"Invalid regex '{regex}': nothing to repeat before '{item}'")
            operand = nfa_stack.pop()
            nfa_stack.append(unary_ops[item](operand))

        # 3. Binary operator (@, |) -> pops right then left, combines, pushes back
        elif item in binary_ops:
            if len(nfa_stack) < 2:
                raise ValueError(f"Invalid regex '{regex}': missing operand for '{item}'")
            right = nfa_stack.pop()
            left = nfa_stack.pop()
            nfa_stack.append(binary_ops[item](left, right))

    if len(nfa_stack) != 1:
        raise ValueError(f"Invalid regex '{regex}': stack ended with {len(nfa_stack)} NFAs.")

    return nfa_stack[0]


def epsilonClosure(state: State) -> set[State]:
    """Computes all states reachable from the given state via zero or more 'Ɛ'-transitions."""
    closure: set[State] = {state}
    stack: list[State] = [state]

    while stack:
        curr = stack.pop()
        for target in curr.transitions.get('Ɛ', set()):
            if target not in closure:
                closure.add(target)
                stack.append(target)

    return closure


def combine_NFAs(NFA_list: list[NFA]):
    initial_state = State()
    accept_states: set[accept_State] = set()
    alphabet: set[str] = set()
    states: set[State | accept_State] = {initial_state}

    for nfa in NFA_list:
        initial_state.add_transition('Ɛ', nfa.initial_State)
        accept_states.update(nfa.accept_States)
        alphabet.update(nfa.alphabet)
        states.update(nfa.states)

    return NFA(initial_state, accept_states, alphabet, states)
