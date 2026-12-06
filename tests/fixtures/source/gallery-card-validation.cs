using System;
using System.ComponentModel.DataAnnotations;
using System.Linq;
using System.Text.Json;
using Microsoft.AspNetCore.Builder;
using Microsoft.AspNetCore.Http;
using Microsoft.AspNetCore.Mvc;
using Microsoft.AspNetCore.Mvc.Abstractions;
using Microsoft.AspNetCore.Mvc.ModelBinding.Validation;
using Microsoft.AspNetCore.Routing;
using Microsoft.Extensions.DependencyInjection;
using Microsoft.Extensions.Logging;

var builder = WebApplication.CreateBuilder();
builder.Logging.ClearProviders();
builder.Services.AddControllers();
using var application = builder.Build();
using var scope = application.Services.CreateScope();
var validator = scope.ServiceProvider.GetRequiredService<IObjectModelValidator>();

object Inspect(string title)
{
    var http = new DefaultHttpContext { RequestServices = scope.ServiceProvider };
    var action = new ActionContext(http, new RouteData(), new ActionDescriptor());
    var card = new GalleryCard(title);
    validator.Validate(action, null, "card", card);
    var errors = action.ModelState.Where(entry => entry.Value!.Errors.Count > 0)
                                  .Select(entry => entry.Key).OrderBy(key => key).ToArray();
    return new { title, errors, accepted = action.ModelState.IsValid };
}

Console.WriteLine(JsonSerializer.Serialize(new {
    framework = typeof(IObjectModelValidator).Assembly.GetName().Name,
    implementation = validator.GetType().FullName,
    samples = new[] { Inspect("Map"), Inspect("") }
}));

public sealed class GalleryCard
{
    public GalleryCard(string title) => Title = title;
    [Required] public string Title { get; }
}
