APPROVED = {"sky": ("sky blue",), "leaf": ("leaf green",)}


def publish_caption(prompt, generate):
    caption = generate()
    accepted = caption in APPROVED[prompt]
    return accepted, caption if accepted else None
