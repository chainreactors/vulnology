def process():
    stream = BytesIO()
    original = stream
    finish(stream)
    observe(original)
    stream.close()
    observe(original)
    stream = BytesIO()
    stream.close()
    original.close()
    observe(stream)
