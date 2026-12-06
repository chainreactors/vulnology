def recognize_badge(image):
    plus = ((0, 1, 0), (1, 1, 1), (0, 1, 0))
    cross = ((1, 0, 1), (0, 1, 0), (1, 0, 1))
    plus_score = 0
    cross_score = 0
    for row in (0, 1, 2):
        for column in (0, 1, 2):
            if image[row][column] == plus[row][column]:
                plus_score = plus_score + 1
            if image[row][column] == cross[row][column]:
                cross_score = cross_score + 1
    margin = plus_score - cross_score if plus_score > cross_score else cross_score - plus_score
    if margin < 3:
        return ("review", margin)
    return ("plus" if plus_score > cross_score else "cross", margin)
