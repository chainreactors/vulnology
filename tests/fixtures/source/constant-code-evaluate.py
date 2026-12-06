def evaluate_caption(label, permitted, trees, evaluate):
    if label not in permitted:
        return None
    return evaluate(trees.Expression(body=trees.Constant(value=label)))
