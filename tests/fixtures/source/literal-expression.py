def build_expression(ast, value):
    return ast.Expression(body=ast.Constant(value=value))
