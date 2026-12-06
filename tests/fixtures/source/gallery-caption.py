TRAINING = [("sky", "blue")] * 3 + [("sky", "gray")] + [("leaf", "green")] * 3 + [("leaf", "gold")]


def fit(model_type):
    model = model_type(2)
    model.fit([[pair] for pair in TRAINING], [token for pair in TRAINING for token in pair])
    return model


def candidates(model, prompt, top_k):
    counts = model.context_counts((prompt,))
    return sorted(counts.items(), key=lambda item: (-item[1], item[0]))[:top_k]


def caption(model, prompt, top_k, random):
    options = candidates(model, prompt, top_k)
    draw = random.randrange(sum(weight for _, weight in options))
    for token, weight in options:
        if draw < weight:
            return prompt + " " + token
        draw -= weight
    raise ValueError("ticket outside the selected model distribution")
